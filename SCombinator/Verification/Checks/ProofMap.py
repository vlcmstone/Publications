"""Check source identity and direct import order. This does not elaborate Lean."""
from pathlib import Path
import csv, hashlib, re
if not __debug__: raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[1]
def rows(name):
    with (root/name).open(encoding="utf-8") as file:
        return list(csv.DictReader(file, delimiter="\t"))
base = rows("Lean/Order.tsv")
readers = rows("Extensions/Reader/ArticleOrder.tsv")
extension = rows("Extensions/Interpreter/Order.tsv")
assert (len(base),len(readers),len(extension)) == (936,32,78)
known = {r["module"]:r for r in readers}
assert len(known) == 32
external = set()
seen = set()
for r in base + extension:
    name = r["module"]
    assert re.fullmatch(r"[a-zA-Z0-9_]+",name) and name not in seen, name
    path = r.get("path_from_Verification","Lean/"+name+".lean")
    if name in known:
        rr = known.pop(name)
        assert rr["sha256"]==r["sha256"] and rr["imports"].replace(","," ").split()==r["imports"].split(),name
        assert path=="Extensions/Reader/"+name+".lean"
    elif "path_from_Verification" in r:
        assert path=="Extensions/Interpreter/"+name+".lean"
    p = root/path
    assert p.resolve().is_relative_to(root) and not p.is_symlink()
    data = p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==r["sha256"],name
    imports = [w for s in re.findall(r"(?m)^[ \t]*(?:public +)?import[ \t]+([^\n]+)",data.decode()) for w in s.split("--")[0].split()]
    assert imports == r["imports"].split(),(name,imports,r["imports"])
    for dep in imports:
        if dep in seen: continue
        assert dep=="Std" or dep in ("Init","Init.Data.Nat.Sqrt.Lemmas") or dep.startswith("Mathlib."),(name,dep)
        external.add(dep)
    seen.add(name)
assert not known and len(seen)==1014 and "ArticleCentral" in seen
print("Sources and order verified for 936 base modules and 32 + 46 extension modules")
print("Direct library imports",sorted(external))
