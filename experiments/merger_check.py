"""Check the cut from [1,2M) to [1,4M) by independent orbit labelling."""
from collections import defaultdict,Counter

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def labels(n):
    tag = [0]*n
    for x in range(1,n):
        path = {}
        while x<n and not tag[x] and x not in path:
            path[x]=len(path)
            x=step(x)
        if x>=n:
            root=next(reversed(path))
        elif tag[x]:
            root=tag[x]
        else:
            root=-min(list(path)[path[x]:])
        for i in path:
            tag[i]=root
    return tag

def check(m):
    a,b=labels(2*m),labels(4*m)
    old=Counter(a[x] for x in range(2,2*m,6))
    full=Counter(b[x] for x in range(2,4*m,6))
    parts=defaultdict(set)
    for x in range(1,2*m):
        parts[b[x]].add(a[x])
    added,linked,cert=Counter(),Counter(),defaultdict(set)
    for x in range(m,2*m):
        if x%3!=1: continue
        r=b[x]
        added[r]+=1
        u=(4*x-1)//3
        if u<2*m or u%3==2: linked[r]+=1
        y=2*x
        if y%54==44 and 4*y<9*m:
            v=(4*y-5)//9
            assert 2*v<2*m and 2*v%6==2 and step(step(v))==y
            assert a[2*v]==u and u not in cert[r]
            cert[r].add(u)
    for r,S in parts.items():
        assert full[r]==added[r]+sum(old[i] for i in S)
        unmatched=sum(i<0 or step(i)%2 and (step(step(i))>=4*m or step(step(i))%2) for i in S)
        assert unmatched<=1 and linked[r]==len(S)-unmatched
    assert all(r in parts for r in full)
    r=max((i for i in parts if i!=b[1]),key=full.__getitem__,default=None)
    if r:
        largest=max(old[i] for i in parts[r])
        others=full[r]-added[r]-largest
        assert others>=len(cert[r])-1
        return m,full[r],largest,others,added[r],len(parts[r]),linked[r],len(cert[r])

if __name__=='__main__':
    print('M J(2M) largest_old other_old new parts bridges short_paths')
    for m in list(range(1,513))+[2**k for k in range(10,20)]:
        row=check(m)
        if m>=1024 and row: print(*row)
