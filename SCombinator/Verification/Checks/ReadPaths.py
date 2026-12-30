"""Replay abstract displacements on concrete tapes. Run with assertions enabled."""
from pathlib import Path
import json
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[1] / "Extensions" / "Producer"
paths = {}
for line in (root / "Scan.txt").read_text().splitlines():
    name, *sides = line.split()
    assert len(sides) == 2 and name not in paths
    paths[name] = []
    for side in sides:
        if side in ("!", "-"):
            paths[name].append(side)
            continue
        write, distance, target, *mask = side.split(",")
        delta = int(distance)
        sign = 1 if delta > 0 else -1
        visits = [(sign*j, j) for j in range(1, abs(delta))
                  if mask and str(j % 8 or 8) in mask[0]]
        paths[name].append((int(write), delta, target, visits))

def encode(op):
    if op is None:
        return "0"
    q, w, d, b = op
    return f"1{w}{d}" + ("00" if b is None else f"1{b}") + "1"*q + "0"

def frame(word):
    raw = "1101" + "0"*9 + "".join("011"+b+"0"*9 for b in "1"+word)
    return "".join("1"+b for b in raw)

visits = Counter()
total = 0
runs = json.loads((root / "Full.json").read_text())
# Jump over an entirely absent record pair in state 1.
extra = dict(machine=[[2,0,1,None]]+[None]*5, input="", output="", steps=30782, position=-60)
for index, run in enumerate(runs+[extra]):
    if index == len(runs):
        baseline = set(visits)
        baseline_count = sum(visits.values())
        assert total == 35810404
    v = "".join(map(encode, run["machine"])) + "1"
    seed = frame("0"*len(v)+"1"+v+run["input"]) + "011"
    ones = {i for i,b in enumerate(seed) if b == "1"}
    pos, boundary, steps, label = 0, len(seed), 0, "boot"
    word = ""
    while True:
        bit = int(pos in ones)
        op = paths[label][bit]
        assert op != "-", (label, bit, steps)
        if op == "!":
            break
        w, delta, target, guards = op
        for offset, j in guards:
            assert pos-offset not in ones, (label, bit, j, steps)
            visits[label, bit, j] += 1
        if pos == boundary:
            assert delta == 1
            word += str(w)
        if w:
            ones.add(pos)
        else:
            ones.discard(pos)
        # Each displacement writes every departure cell, including intermediate cells.
        boundary = max(boundary, pos+1, pos-delta)
        pos -= delta
        label = target
        steps += abs(delta)
        assert steps <= run["steps"]
    assert label == "end" and steps == run["steps"] and pos == run["position"]
    assert word == run["output"]
    suffix = "".join(str(int(i in ones)) for i in range(pos, boundary))
    assert suffix.startswith(frame(word)+"0")
    total += steps
assert len(runs) == 60 and total == 35810404+30782
all_guards = {(k,b,j) for _,k,b,j,*_ in json.loads((root/"Guards.json").read_text())["events"]}
assert set(visits) == all_guards and len(all_guards) == 246
assert all_guards - baseline == {(k,0,j) for k in ("skip0","skip1") for j in (3,4)}
print("original 60",baseline_count,"restricted visits",len(baseline),"of 246")
print("with empty-pair jump",total,"moves",sum(visits.values()),"restricted visits",len(visits),"of 246")

# Compare every cell of the printed table with the path certificate.
events=json.loads((root/"Guards.json").read_text())["events"]
rows=[s.split(chr(92))[0].split("&") for s in (root.parents[1]/"Figures"/"VisitCounts.tex").read_text().splitlines() if s and s[0].isalpha() and "&" in s and not s.startswith("Phase")]
names=['count','file','input','read','move','send','jump','total']
assert len(rows)==len(names) and set(names[:-1])=={r[0] for r in events}
for name,row in zip(names,rows):
    fields=Counter(e[5] for e in events if name=="total" or e[0]==name)
    assert list(map(int,row[1:]))==[fields[f] for f in "OCHTUPJV"]+[sum(fields.values())],name
print("printed guard counts verified")
