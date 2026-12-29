"""Exact unit inverse-word counts, rows modulo 3^(n+1).
'other' deletes the largest first-parent contribution for each row and total.
"""
def clocks(cap, depth):
    prev = [[0], [1], [1]]
    for n in range(1, depth+1):
        size = n*cap+1
        floor, side = [cap**n]*size, [cap**n]*size
        rows = []
        for y in range(3*len(prev)):
            counts, biggest = [0]*size, [0]*size
            rows.append(counts)
            if y % 3 == 0:
                continue
            for e in range(1,cap+1):
                z,rem = divmod((y << e)-1,3)
                if rem or z % 3 == 0:
                    continue
                for s,num in enumerate(prev[z%len(prev)]):
                    counts[s+e] += num
                    biggest[s+e] = max(biggest[s+e],num)
            for d,c in enumerate(counts):
                floor[d] = min(floor[d],c)
                side[d] = min(side[d],c-biggest[d])
        yield n,{d:c for d,c in enumerate(floor) if c},{d:c for d,c in enumerate(side) if c}
        prev = rows

if __name__ == "__main__":
    for cap in [5,6,8]:
        for n,m,b in clocks(cap,8):
            print("cap",cap,"depth",n,"all",m,"other",b)
