import os
import sys

sys.setrecursionlimit(10000)

_CACHE = {}


def layout(n):
    got = _CACHE.get(n)
    if got is not None:
        return got
    peers = []
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    for r in range(n):
        for c in range(n):
            ps = [r * n + k for k in range(n) if k != c]
            ps += [k * n + c for k in range(n) if k != r]
            peers.append(tuple(ps))
    below = [0] * (n + 2)
    above = [0] * (n + 2)
    for v in range(n + 2):
        below[v] = (1 << v) - 2 if v >= 1 else 0
        above[v] = ((1 << (n + 1)) - 2) ^ ((1 << (v + 1)) - 2)
    got = (tuple(peers), tuple(units), below, above)
    _CACHE[n] = got
    return got


def solve(n, givens, ineqs):
    peers, units, below, above = layout(n)
    cells = n * n
    greater = [[] for _ in range(cells)]
    lesser = [[] for _ in range(cells)]
    for a, b in ineqs:
        greater[a].append(b)
        lesser[b].append(a)
    greater = [tuple(x) for x in greater]
    lesser = [tuple(x) for x in lesser]
    degree = [len(greater[i]) + len(lesser[i]) for i in range(cells)]

    # Longest inequality chains bound each cell before search starts.
    lo = [1] * cells
    hi = [n] * cells
    order = []
    state = [0] * cells

    def visit(i):
        state[i] = 1
        for j in greater[i]:
            if state[j] == 0:
                visit(j)
            if lo[j] < lo[i] + 1:
                lo[j] = lo[i] + 1
        state[i] = 2
        order.append(i)

    for i in range(cells):
        if state[i] == 0 and lesser[i]:
            visit(i)
    for i in order:
        for j in lesser[i]:
            if hi[j] > hi[i] - 1:
                hi[j] = hi[i] - 1

    full = (1 << (n + 1)) - 2
    dom0 = []
    for i in range(cells):
        g = givens[i]
        if g:
            dom0.append(1 << g)
        else:
            dom0.append(full & above[lo[i] - 1] & below[hi[i] + 1])

    def propagate(dom, stack):
        inq = bytearray(cells)
        for i in stack:
            inq[i] = 1
        while stack:
            i = stack.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                for p in peers[i]:
                    pd = dom[p]
                    if pd & d:
                        pd &= ~d
                        if pd == 0:
                            return False
                        dom[p] = pd
                        if not inq[p]:
                            inq[p] = 1
                            stack.append(p)
            if not greater[i] and not lesser[i]:
                continue
            mn = (d & -d).bit_length() - 1
            keep = above[mn]
            for j in greater[i]:
                jd = dom[j]
                nd = jd & keep
                if nd != jd:
                    if nd == 0:
                        return False
                    dom[j] = nd
                    if not inq[j]:
                        inq[j] = 1
                        stack.append(j)
            mx = d.bit_length() - 1
            keep = below[mx]
            for j in lesser[i]:
                jd = dom[j]
                nd = jd & keep
                if nd != jd:
                    if nd == 0:
                        return False
                    dom[j] = nd
                    if not inq[j]:
                        inq[j] = 1
                        stack.append(j)
        return True

    def hidden(dom):
        # A value with one home left in a row or column must live there,
        # and two cells holding the same pair lock those values out of
        # the rest of their row or column.
        full_mask = (1 << (n + 1)) - 2
        while True:
            stack = []
            for unit in units:
                once = 0
                twice = 0
                for cell in unit:
                    m = dom[cell]
                    twice |= once & m
                    once |= m
                if once != full_mask:
                    return False
                homes = once & ~twice
                while homes:
                    bit = homes & -homes
                    homes ^= bit
                    for cell in unit:
                        if dom[cell] & bit:
                            if dom[cell] != bit:
                                dom[cell] = bit
                                stack.append(cell)
                            break
            if stack:
                if not propagate(dom, stack):
                    return False
                continue
            changed = []
            for unit in units:
                seen = {}
                for cell in unit:
                    m = dom[cell]
                    if m.bit_count() == 2:
                        seen[m] = seen.get(m, 0) + 1
                for m, count in seen.items():
                    if count == 2:
                        for cell in unit:
                            if dom[cell] != m and dom[cell] & m:
                                nd = dom[cell] & ~m
                                if nd == 0:
                                    return False
                                dom[cell] = nd
                                changed.append(cell)
            if not changed:
                return True
            if not propagate(dom, changed):
                return False

    def search(dom, stack):
        if not propagate(dom, stack):
            return None
        if not hidden(dom):
            return None
        best = -1
        best_key = None
        for i in range(cells):
            d = dom[i]
            k = d.bit_count()
            if k > 1:
                key = (k, -degree[i])
                if best_key is None or key < best_key:
                    best_key = key
                    best = i
                    if k == 2 and degree[i] >= 4:
                        pass
        if best < 0:
            return dom
        d = dom[best]
        values = []
        while d:
            b = d & -d
            d ^= b
            values.append(b)
        for b in reversed(values):
            child = dom[:]
            child[best] = b
            got = search(child, [best])
            if got is not None:
                return got
        return None

    solved = search(dom0, list(range(cells)))
    return [d.bit_length() - 1 for d in solved]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    try:
        names = [x for x in os.listdir(in_dir) if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
    else:
        name = "stdin.in"
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    pos = 0
    t = nums[pos]
    pos += 1
    out = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        givens = nums[pos:pos + n * n]
        pos += n * n
        ineqs = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos:pos + 4]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        grid = solve(n, givens, ineqs)
        for r in range(n):
            out.append(" ".join(map(str, grid[r * n:(r + 1) * n])))
    text = "\n".join(out) + "\n"
    if names:
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
