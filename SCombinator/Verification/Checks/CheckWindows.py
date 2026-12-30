from pathlib import Path
import json
e=Path(__file__).resolve().parents[1]/"Evidence"
if not __debug__: raise RuntimeError("Enable assertions")
def observe(w):
    assert set(w)<=set('01')
    if len(w)<53738:return 'Waiting'
    if w.endswith('00011101111'):return 'End'
    if not w.endswith(('11100111001100110','00011000110011001')):return 'Silent'
    if any(w[-1-d]!=w[-1] for d in (1698,49537,51395)):return 'Silent'
    return int(w[-1]!=w[-53738])
checks={'zero':{156054953:0,180000000:'Silent'},'repeat':{167101666:1,350393848:1,351000000:'Silent'},
        'left':{149079906:0,180000000:'Silent'},'silent':{180000000:'Silent'},'halt':{65342782:'End',65342898:'Silent'}}
for name,row in checks.items():
    text=(e/f'Stream-{name}.txt').read_text().splitlines()
    assert text[0].split()[0]==name and text[-1]==f'through {max(row)}'
    assert text[1:-1]==(['flat 65342771','end 65342782'] if name=='halt' else [f'emit {k} {v}' for k,v in row.items() if isinstance(v,int)])
    for h,v in row.items():
        w=(e/'Windows'/f'window-{name}-{h}.txt').read_text().strip()
        assert len(w)==53738 and observe(w)==v and observe(w[1:])=='Waiting'
        if type(v)==int:assert observe(str(1-int(w[0]))+w[1:])==1-v
        print(name,h,v)
# Each omitted coordinate creates a collision within these tabulated projections.
t=json.loads((e.parent/'Extensions/Progressive/Writers.json').read_text())['report']
for i,u,v in [(4,(63,0),(8,1)),(6,(33,0),(31,0)),(7,(33,0),(20,0)),(9,(33,0),(63,0))]:
    a,b=[next(x for x in t if tuple(x[:2])==s and x[2]==0) for s in (u,v)]
    assert [j for j in (4,6,7,9) if a[j]!=b[j]]==[i]
print('Four single-coordinate collisions confirmed')
