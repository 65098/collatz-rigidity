"""Integer checks for ScaleGoal.sandwich. No Lean certificates are generated."""
from array import array
from sys import argv


def slow(m):
    """Follow directed edges until exit or repetition. Group by last vertex or cycle minimum."""
    groups = {}
    for x in range(1, 2*m):
        order, path, y = {}, [], x
        while y < 2*m and y not in order:
            order[y] = len(path)
            path.append(y)
            y = (3*y+1)//2 if y % 2 else y//2
        key = path[-1] if y >= 2*m else min(path[order[y]:])
        groups.setdefault(key, []).append(x)
    counts = []
    for vs in groups.values():
        if 1 in vs:
            continue
        top = sum(v >= m for v in vs)
        joins = sum(v % 6 == 2 for v in vs)
        assert top == sum(v % 2 for v in vs)
        assert joins <= top
        assert all(top <= r*(joins+1)+2*m//3**r for r in range(12))
        counts.append((min(vs), top, joins))
    return sorted(counts)


def scan(last):
    """Add vertex y and every edge to smaller vertices when the cutoff reaches y+1."""
    size = 2 << last
    parent = array('I', range(size))
    odd = array('I', [0]) * size
    join = array('I', [0]) * size

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def merge(x, y):
        a, b = root(x), root(y)
        if a == b:
            return
        if b < a:
            a, b = b, a
        parent[b] = a
        odd[a] += odd[b]
        join[a] += join[b]

    print('M,peak,maxJoins,peak_root,join_root,worst_M,worst_joins')
    worst, denom = 0, 1
    for m in range(1, 1+size//2):
        for y in (2*m-2, 2*m-1):
            odd[y] = y % 2
            join[y] = int(y % 6 == 2)
            if y % 2 == 0:
                merge(y, y//2)
            if y % 3 == 2:
                merge(y, (2*y-1)//3)
        # Within a dyadic interval, an unchanged maximum divided by M only falls.
        for x in (2*m-2, 2*m-1):
            a = root(x)
            if a > 1 and join[a]*denom > worst*m:
                worst, denom = join[a], m
        if m > 128 and m & (m-1):
            continue
        groups = ((x, odd[x], join[x]) for x in range(2, 2*m) if parent[x] == x)
        if m <= 128:
            groups = list(groups)
            assert groups == slow(m), m
        highest = most = high_root = most_root = 0
        for a, h, j in groups:
            if h > highest:
                high_root, highest = a, h
            if j > most:
                most_root, most = a, j
        assert most <= highest
        assert all(highest <= r*(most+1)+2*m//3**r for r in range(20))
        if not m & (m-1):
            assert worst*m >= most*denom
            print(m, highest, most, high_root, most_root, denom, worst, sep=',', flush=True)
            worst, denom = most, m


if __name__ == '__main__':
    scan(int(argv[1]) if len(argv)>1 else 18)
