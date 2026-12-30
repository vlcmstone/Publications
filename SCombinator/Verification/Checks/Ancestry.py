"""Reverse an application address through the open head contractions of C.7."""
def app(a,*args):
    for b in args: a=(a,b)
    return a
s,x='S','x'
T=(s,s)
F=(T,s)
def D(a): return (s,(s,a))
W=D(T)
body=app(s,app(s,T,s),s)
def run(key,N,k,expected):
    t=app(D(body),key,x)
    depth=[]
    for _ in range(N):
        a=[]
        while isinstance(t,tuple):
            t,b=t
            a.append(b)
        if t!=s or len(a)<3: raise ValueError('stuck')
        f,g,u=a.pop(),a.pop(),a.pop()
        depth.append(len(a))
        t=app((f,u),(g,u),*reversed(a))
    for _ in range(k): t=t[0]
    if t!=(x,expected): raise ValueError('incorrect return')
    # L^h points to the contracted application. Outside it addresses persist.
    p='L'*k
    paths=[]
    origins={'LL':'LLR','LR':'R','RL':'LR','RR':'R'}
    for h in reversed(depth):
        root='L'*h
        if p.startswith(root):
            v=p[h:]
            p=root+('' if len(v)<2 else origins[v[:2]]+v[2:])
        paths.append(p)
    return depth,paths[::-1]
for name,N,k,key,expected in [('B',25,10,W,(s,(W,x))),('G',22,11,(s,F),(s,app(s,F,x)))]:
    heights,paths=run(key,N,k,expected)
    good=[i for i,p in enumerate(paths) if 'R' not in p]
    print(name, heights,good,paths)
    if good != [0,1,2,3,4,11 if name=='B' else 10]: raise ValueError('ancestry')
    for j in range(N):
        if j in good or N-j<=19: continue
        if not (name=='B' and j==5 and 11 in good and (11-j)+(N-12)==19):
            raise ValueError('uncovered offset')
