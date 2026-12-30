"""Cross-check the odd correction against all coprime shapes."""

from math import gcd

from strict import strict


def prediction(t, h):
    return min([(t, 0, 0)]+[(l*z, l, z) for l in range(1, t)
               for z in range(1, h) if gcd((t-l)*h+z, t*h-z) == 1])


def brute(t, h):
    best = 2*t-1
    # Allow every nonnegative triple including formal ones that cannot
    # occur in a simple digraph. Skip a triple only if the independent
    # product bound cannot improve the maximum.
    for l in range(2*t+1):
        for x in range(2*t-l+1):
            for y in range(min(x, 2*t-l-x)+1):
                a, b = l+x, l+y
                if 2*x*b*h <= best:
                    continue
                for u in range(1, a*h+1):
                    for w in range(min(b*h, (x+y)*h-u), 0, -1):
                        if gcd(u, w) == 1:
                            best = max(best, a*w+b*u)
                            break
    return best


def check():
    count = searched = 0
    values = {}
    for t in range(2, 18):
        for h in range(2, 31):
            d, l, z = prediction(t, h)
            assert 0 < d <= min(t, h)
            assert h == 2 or 2*d < h
            length = 2*t*t*h-d
            assert brute(t, h) == length
            u, w = ((t-l)*h+z, t*h-z) if l else (t*h-1, t*h)
            search = t <= 3 and h <= 6
            assert strict(l, t, t-l, h, u, w, search)[0] == length
            searched += search
            count += 1
            values.setdefault(d, (2*t-1, h, length))
    print("shape maxima, complete direct searches", count, searched)
    print("first examples by defect (n, H, length)", values)


if __name__ == "__main__":
    check()
