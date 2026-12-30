"""Rebuild two self-contained pages from the supplied data. Python 3.10+."""
import base64, hashlib, html, json, re, sys
from pathlib import Path
assert __debug__, 'Enable assertions'
src=Path(__file__).resolve().parent
proof=src.parent/'Verification'
data=proof/'Evidence'
tapes=['110','111','100']
def text(path): return path.read_text(encoding='utf-8')
def digest(b):return hashlib.sha256(b).hexdigest()
def get(name):return json.loads(text(data/(name+'.json')))
def load():
    global prefix,scan,records,table,checks,tail,entry,exitstates,examples,root
    raw=text(src/'Head.js')
    table=json.loads(re.search('^const alphabet=(.*)$',raw,re.M)[1].rstrip(';'))
    assert len(table)==106
    wl=text(proof/'WolframLanguage/Fixed50.wl')
    def array(name):
        s=re.search('^'+name+'=(.*);$',wl,re.M)[1]
        return json.loads(s.replace('{','[').replace('}',']').replace('Null','null'))
    assert table==array('SmallTableS')
    rows=array('rows')
    assert len(rows)==50
    assert json.loads(re.search('^const lines=(.*)$',raw,re.M)[1].rstrip(';'))==dict(order=[r[0] for r in rows],rows=[r[1:] for r in rows])
    scan=json.loads(text(src/'Steps.json'))
    prefix=scan['110']['steps']
    assert len(prefix)==16
    short=get('LongInputs')['result']
    records={n:get('Long'+n)['final'] for n in tapes[:2]}
    records['100']=short['100']
    checks={}
    for n,r in records.items():
        z=scan[n]['first']
        assert z['mass']=='679547' and z['height']==6357 and z['nodes']==1359093
        assert z['reader']==1 and z['wire']==r['channel']
        assert r['seed']==dict(leaves=679547,nodes=1359093,height=6357,hash=list(map(int,z['hash'].split(' / '))))
        assert scan[n]['steps']==prefix
        b,q,w=z,1,''
        for a in prefix:
            d=int(a['mass'])-int(b['mass'])
            assert d==int(b['next'])-1==int(a['delta'])
            w+=str(d%2)
            signal,q=table[q-1][d%2]
            assert not signal and w==a['bits'] and q==a['state']
            b=a
        assert w=='1100001001100011' and q==11 and b['mass']=='13650366'
        h={c['i']:c['bits'] for c in r['checks']}
        assert h[65536]==short[n]['checks'][1]['bits']
        checks[n]=h[16777216]
        assert len(checks[n])==64 and checks[n]==short[n]['checks'][2]['bits']
        if n=='100':
            assert not r['events'] and r['N']==16777216 and r['first']==r['flat']==r['sealed']==-1
            continue
        wl=get('Native'+n)['jobs'][0]
        j=r['first']
        (e,u),(end,k)=r['events']
        assert j==end==r['flat']==r['sealed']==wl['first'] and r['after']==128
        assert j+128==r['N']==wl['through'] and r['committed']==wl['word']==r['word']==str(u-1)
        assert e==wl['emitted'] and e<j and k==3 and u in (1,2)
        assert [(a['i'],a['q']) for a in r['windows']]==[(e,1),(j,104)]
        assert all(len(a['bits'])==64 for a in r['windows'])
    assert len({r['checks'][1]['bits'] for r in records.values()})==1
    assert next(i for i,(a,b) in enumerate(zip(checks['110'],checks['111'])) if a!=b)==2
    for i in [0,1]:
        assert records['110']['windows'][i]['bits']==records['111']['windows'][i]['bits']
    assert scan['square']['LR']==scan['square']['RL'] and scan['square']['L']!=scan['square']['R']
    # Use the silent prefix and observed end state only. No output letter enters this computation.
    def paths(window):
        candidates=[]
        for q in range(1,len(table)+1):
            if q==104:continue
            seq=[q]
            for i,c in enumerate(window['bits']):
                event,q=table[q-1][int(c)]
                seq.append(q)
                if i<63 and event:break
            else:
                if q==window['q'] and event:candidates.append((seq,event))
        return candidates
    emitted,validated=records['110']['windows']
    before=paths(emitted)
    exitstates=sorted(set((s[-2],event) for s,event in before))
    assert (62,1) in exitstates and (93,2) in exitstates
    candidates=paths(validated)
    assert len(candidates)==8 and all(event==3 for _,event in candidates)
    first=next(i for i in range(65) if len({s[i] for s,_ in candidates})==1)
    assert first==6
    entry=[s[0] for s,_ in candidates]
    states=candidates[0][0]
    tail=[(i,states[i],int(validated['bits'][i]),states[i+1]) for i in range(first,64)]
    assert tail[-1]==(63,102,1,104)
    assert all(s[first:]==states[first:] for s,_ in candidates)
    examples=[binary(c) for c in '01']
    root='https://github.com/vlcmstone/Publications/'
    print('window',entry,'synchronized state',states[first],'last eight',states[-9:],'emission paths',exitstates)
    print('two binary runs',examples)

def binary(letter):
    raw=(proof/'Extensions/Producer/Compact.hex').read_bytes()
    assert digest(raw)=='b91890291bdbe729367a4d0377e0c9cea96080042936ffddfd56a36fb1b10ef3'
    stream=iter(''.join(f'{x:08b}' for x in bytes.fromhex(raw.decode('ascii'))))
    def read():
        if next(stream)=='1':return None
        b=next(stream)
        assert next(stream)=='0'
        d=2*int(next(stream))-1
        q=0
        while next(stream)=='0':q=2*q+int(next(stream))
        assert q<828
        return q,b,d
    rom=[]
    for _ in range(1656):
        a=read()
        assert a==read()
        rom.append(a)
    assert next(stream,None) is None
    def frame(w):
        s='1101'+'0'*9+''.join('011'+b+'0'*9 for b in '1'+w)
        return ''.join('1'+b for b in s)
    v='1111'+letter+'100001'
    tape=frame('0'*len(v)+'1'+v)+'011'
    end=len(tape)
    t=dict(enumerate(tape))
    x=q=k=0
    log=[]
    while True:
        a=rom[2*q+int(t.get(x,'0'))]
        if a is None:break
        assert k<30000
        q,b,d=a
        if x==end:
            log.append((k+1,b))
            end+=1
        t[x]=b
        x+=d
        k+=1
    assert len(log)==1 and log[0][1]==letter and x==-94
    assert ''.join(t.get(y,'0') for y in range(x,end))==frame(letter)+'01'+'0'*15+'0'*(len(tape)-3)+'101'
    return v,log[0][0],k,letter


def label(ident,title,cls=''):
    return f'<label for="{ident}" class="{cls}">{title}</label>'
def radio(ident,group,on=False):
    return f'<input id="{ident}" type="radio" name="{group}"'+(' checked' if on else '')+'>'
def draw(t,caption):
    # A branch is an application. Tagged subtrees are copies of x.
    edges=[];points=[]
    def visit(node,i,j,tag=False):
        if node=='S':
            x=i[0];i[0]+=29
        else:
            if len(node)==1:
                return visit(node[0],i,j,True)
            a=visit(node[0],i,j+1,tag)
            b=visit(node[1],i,j+1,tag)
            x=(a+b)/2
            edges.append(f'<path class="{"accent" if tag else "twig"}" d="M{a:g} {j*26+38} L{x:g} {j*26+12} L{b:g} {j*26+38}"/>')
        y=j*26+12
        if node=='S':points.append(f'<text x="{x:g}" y="{y+6}" class="{"copy" if tag else "leaf"}">S</text>')
        else:points.append(f'<circle cx="{x:g}" cy="{y}" r="3.6" class="{"copy" if tag else "leaf"}"/>')
        return x
    def size(n):return 1 if n=='S' else sum(map(size,n))
    visit(t,[125-14.5*(size(t)-1)],0)
    return '<svg viewBox="0 0 250 130" role="img" aria-label="'+caption+'">'+''.join(edges+points)+'</svg>'
def trees():
    result=''
    for i,x in enumerate(['S',('S','S'),('S',('S','S'))]):
        a=((('S','S'),'S'),(x,))
        b=(('S',(x,)),('S',(x,)))
        result+=f'<article class="case x{i}"><div class="tree"><div>Before · {4+i} leaves{draw(a,"One copy of x")}</div><span>→</span><div>After · {4+i*2} leaves{draw(b,"Two copies of x")}</div></div><div class="law">ΔL = {i+1} − 1 = <b>{i}</b> <span>→</span> parity <b>{i%2}</b></div></article>'
    return result
def byTape(fn):
    return ''.join(f'<span class="only i{n}">{fn(records[n])}</span>' for n in tapes[:2])
def deck(name,frames):
    k=len(frames)
    play=name+'play'
    pause=name+'pause'
    out='<form class="deck">'+radio(play,name)+f'<input type="checkbox" id="{pause}">'
    rules=[]
    cards=[]
    for i,s in enumerate(frames):
        ident=name+str(i)
        out+=radio(ident,name,i==0)
        step=label(name+str((i+1)%k),'Step →' if i+1<k else 'Restart')
        cards.append(f'<div class="frame f{i}">{s}<div class="row">{step}<small>{i+1} / {k}</small></div></div>')
        rules.append(f'#{ident}:checked~.show .f{i}'+'{visibility:visible}')
        rules.append(f'#{play}:checked~.show .f{i}'+'{animation:'+(f'flash 1.4s step-end {i*1.4:.1f}s' if i<k-1 else f'stay .1s step-end {i*1.4:.1f}s forwards')+'}')
    out+=f'<div class="controls">{label(play,"▶ Play","start")}{label(pause,"Ⅱ Pause","stop")}{label(pause,"▶ Resume","again")}<button type="reset">Reset</button>{label(name+str(k-1),"End")}</div>'
    out+='<div class="show">'+''.join(cards)+'</div></form>'
    rules.append(f'#{play}:checked~.controls .start,#{pause}:checked~.controls .stop'+'{display:none}')
    rules.append(f'#{play}:checked~#{pause}:not(:checked)~.controls .stop,#{play}:checked~#{pause}:checked~.controls .again'+'{display:inline-flex}')
    rules.append(f'#{play}:checked~#{pause}:checked~.show .frame'+'{animation-play-state:paused}')
    rules.append(f'#{pause}:checked~.controls .start'+'{font-size:0}'+f'#{pause}:checked~.controls .start:after'+'{content:"Load paused";font-size:15px}')
    return out,''.join(rules)
def strip(w,focus=-1):
    return ''.join(f'<b class="bit c{c}'+(' hot' if i==focus else '')+'">'+c+'</b>' for i,c in enumerate(w))
def prefixDeck():
    cards=[]
    b=scan['110']['first']
    q=1
    for i,a in enumerate(prefix):
        bit=a['bits'][-1]
        q1=a['state']
        cards.append(f'''<div class="row"><small>Contraction {i+1}</small><span class="mute">No emission</span></div>
<div class="value">{int(b['mass']):,} → {int(a['mass']):,} <em>leaves</em></div>
<div class="line"><strong>+{int(a['delta']):,}</strong> → <b class="token">{bit}</b> → <strong>q{q} → q{q1}</strong></div>
<div class="strip">{strip(prefix[-1]['bits'],i)}</div>''')
        b,q=a,q1
    return deck('a',cards)
def lateDeck():
    cards=[]
    word=byTape(lambda r:r['word'])
    for i,q,c,q1 in tail[-8:]:
        time=byTape(lambda r:format(r['first']-63+i,','))
        event='Validate' if i==63 else 'Pending'
        cards.append(f'''<div class="row"><strong>{time}</strong><small>{event}</small></div>
<div class="line">bit <b class="token">{c}</b> → <strong>q{q} → q{q1}</strong></div>
<div class="strip short">{strip(records['110']['windows'][1]['bits'][-8:],i-56)}</div>
<div>{'Both readers confirm' if i==63 else 'Provisional raw word'} <b>{word}</b></div>''')
    for offset,caption in [(1,'Flat step'),(128,'Still valid')]:
        time=byTape(lambda r:format(r['first']+offset,','))
        t='ΔL = 0 &nbsp;·&nbsp; parity 0' if offset==1 else '128 steps past validation'
        hint='This step leaves the first validated tree.' if offset==1 else 'This is the end of the recorded run.'
        cards.append(f'<div class="row"><strong>{time}</strong><small>{caption}</small></div><div class="value">{t}</div><span>{hint}</span><div>Committed raw word <b>{word}</b></div>')
    return deck('e',cards)
def compare():
    body=''
    for n,r in records.items():
        a=f"{r['events'][0][0]:,}" if n!='100' else 'None'
        b=f"{r['first']:,}" if n!='100' else 'Diverges'
        body+=f'<tr><th>{n}</th><td>{a}</td><td>{b}</td><td>{r["word"] or "—"}</td></tr>'
    for i in [0,1]:
        assert records['110']['windows'][i]['bits']==records['111']['windows'][i]['bits']
    aligned=''
    for start in range(0,64,16):
        aligned+=f'<p class="mute">Contractions {16777153+start:,} – {16777168+start:,}</p>'
        for n in tapes:
            data=''.join(f'<mark>{b}</mark>' if checks['110'][j]!=b else b for j,b in enumerate(checks[n][start:start+16],start))
            aligned+=f'<div class="pair">{n} <code>{data}</code></div>'
    return body,aligned
# The next comparison uses complete-cell decoding.
def different():
    tests={u['name']:u for u in json.loads(text(proof/'Checks/Nonempty.json'))}
    a,b=tests['move0'],tests['move1']
    assert a['mat']==b['mat'] and len(a['z'])==len(b['z'])
    assert [i for i,(u,v) in enumerate(zip(a['z'],b['z'])) if u!=v]==[2]
    rows=[]
    for line in text(data/'Nonempty.txt').splitlines():
        name,raw,y,j,flat,alarm,end=re.fullmatch(r'(\w+) raw ([01]+) output ([01]) commit (\d+) flat_from (\d+) alarm (\d+) through (\d+)',line).groups()
        j=int(j)
        assert j==int(flat) and j+12==int(alarm) and j+128==int(end)
        test=tests.pop(name)
        tape=list(map(int,test['z']))+[0,0]
        q=i=0
        while True:
            l,r=test['mat'][q][tape[i]]
            assert l==r and i<=4
            if l is None:break
            q,tape[i],step=l
            assert step==1
            i+=1
        pos=i
        bits=''
        while tape[pos]:
            bits+=str(tape[pos+1]);pos+=2
        assert bits==test['raw']==raw and j==test['forecast']
        assert len(raw) in (39,40) and raw[29]==y
        if name.startswith('move'):
            assert i in (2,4)
            rows.append(f'<tr><td>{test["z"][2]}</td><td>{i}</td><td>{len(raw)}</td><td>{j:,}</td><td>{y}</td></tr>')
    assert not tests and len(rows)==2
    return ''.join(rows)


def square():
    return ''.join('<samp class="p'+k+'">'+v+'</samp>' for k,v in scan['square'].items() if k!='RL')
def build(live):
    s=text(src/'Page.html')
    early,c1=prefixDeck()
    late,c2=lateDeck()
    rows,aligned=compare()
    data=dict(TREES=trees(),PREFIX=early,TAIL=late,STYLES=c1+c2,ROWS=rows,
        ALIGNED=aligned,SHARED=records['110']['windows'][1]['bits'],
        EMIT=records['110']['windows'][0]['bits'],SQUARE=square(),
        DIFFERENT=different(),EXAMPLES=''.join(f'<tr><td><code>{v}</code></td><td>{e:,}</td><td>{h:,}</td><td>{letter}</td></tr>' for v,e,h,letter in examples),
        LIVE=text(src/'Live.html') if live else '',
        MODE='Offline edition · Live and recorded examples' if live else 'Interactive guide · Recorded examples',
        ENTRY=str(tail[0][1]),LAST=str(tail[-8][1]),ROOT=root)
    for k,v in data.items():
        assert '@'+k+'@' in s,k
        s=s.replace('@'+k+'@',v)
    js=''
    if live:
        s=s.replace('</style>',text(src/'Screen.css')+'</style>')
        s=s.replace('Offline edition · Live and recorded examples','Live calculations and recorded examples')
        s=s.replace('The unrecorded intervals may contain earlier differences.', 'Use Find first differences above to compare every step in the early prefix.')
        s=s.replace('Play starts the sequence, Pause holds it and Reset goes back to the first frame.', 'Play advances from here. Pause holds this step. Reset returns to the start. Restart plays from the beginning.')
        js='(()=>{\n'+text(src/'Head.js')+'\n'+text(src/'Live.js')+'\n})();'
        s=s.replace('</body>','<script>'+js+'</script></body>')
    css,=re.findall(r'<style>(.*?)</style>',s,re.S)
    h=lambda t:"'sha256-"+base64.b64encode(hashlib.sha256(t.encode()).digest()).decode()+"'"
    s=s.replace('@STYLE@',h(css)).replace('@SCRIPT@',h(js) if live else "'none'")
    assert not re.search(r'@[A-Z]+@',s)
    assert 'url(' not in css and '@import' not in css
    return s.encode('utf-8')
if __name__=='__main__':
    load()
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
    folder.mkdir(exist_ok=True,parents=True)
    for live,name in [(True,'S-Combinator-Explorer.html'),(False,'Guide.html')]:
        b=build(live)
        (folder/name).write_bytes(b)
        print(name,len(b),digest(b))
