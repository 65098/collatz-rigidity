"""Compare executable Lean data with an independent shortcut-step calculation."""
import json
import subprocess

query = """import CollatzResearch
#eval (List.range 11).map fun d => (List.range (2^d)).map fun i =>
  let x := 2^d+i
  let (z,s) := WordClasses.key d x
  [z,s,CentralSupport.cost d s,CoverProgress.fee x d,CoverProgress.price d x]
"""
rows = json.loads(subprocess.check_output(['lean','--stdin'], input=query, text=True))
if len(rows) != 11:
    raise SystemExit('Incomplete shell list')
for d, shell in enumerate(rows):
    n = 2**d
    if len(shell) != n:
        raise SystemExit(f'Incomplete shell {d}')
    endpoints = {}
    variance = 0
    for x, row in enumerate(shell, n):
        z, s, fee, loss = x, 0, 1, 0
        for j in range(d):
            if z % 2:
                s += 1
                loss = 3*loss + 2**j
                fee = 123*fee//100 + 2
                z = (3*z+1)//2
            else:
                fee = 71*fee//100 + 1
                z //= 2
        cost = (2*s-d)**2
        variance += cost
        if row != [z,s,cost,fee,loss+3**s] or loss+3**s > n*fee**2:
            raise SystemExit(f'Incorrect data at {d=}, {x=}')
        if endpoints.setdefault(z,s) != s or z//3**s != 1:
            raise SystemExit(f'Endpoint mismatch at {d=}, {x=}')
    if variance != n*d:
        raise SystemExit(f'Incorrect variance at {d=}')
    high = sum(3**(d-s) for s in endpoints.values() if 8*s >= 5*d)
    if 6**d*high**8 > 5**d*3**(8*d):
        raise SystemExit(f'High support mismatch at {d=}')
print('2047 source records across 11 shells checked')
