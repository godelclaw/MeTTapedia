"""An unbounded two-path merge with the output bits forced along both paths."""

from port_surface import sphere
from readback import require


def antiprism(n):
    edges = set()

    def join(u, v):
        edges.add((min(u, v), max(u, v)))

    for i in range(n):
        j = (i+1) % n
        join(2*n, i)
        join(2*n+1, n+i)
        join(i, j)
        join(n+i, n+j)
        join(i, n+i)
        join(j, n+i)
    return sorted(edges)


def half(graph, bits, side, shade):
    require(len(bits) == len(shade) == len(graph), "word lengths")
    for x, row in enumerate(graph):
        require((bits[x] == side) == (shade[x] in "01"), "shade domain")
        for y in row:
            if bits[y] == bits[x] == side:
                require(shade[y] != shade[x], "same shade on edge")
            if bits[y] == bits[x]:
                require(all(bits[z] != bits[x] for z in row & graph[y]), "constant triangle")


def run(a, b):
    require(min(a, b) > 0, "positive half-lengths")
    k, m = 2*a, 2*b
    second, n = k+4, k+m+8
    north, south = 2*n, 2*n+1
    edges = antiprism(n)
    graph = sphere(2*n+2, edges)

    # In each word the top cycle comes first, then the lower cycle, then the poles.
    tail = "10"*a + "0100" + "10"*b + "1000" + "01"
    left = "01"*a + "1011" + "01"*b + "1011" + tail
    right = "10"*a + "1011" + "10"*b + "1011" + tail
    target = "01"*a + "1011" + "10"*b + "1011" + tail
    lower0 = "-1"*(a-1) + "-0" + "1-01" + "-1"*(b-1)
    lower1 = "1-"*a + "-1--" + "1-"*b + "1---" + "-0"
    half(graph, left, "0", "0-"*a + "-0--" + "0-"*b + "-0--" + lower0 + "-0-1011-")
    half(graph, right, "1", "0-"*a + "0-01" + "0-"*b + "0-01" + lower1)
    zero = "0-"*a + "-0--" + "-0"*b + "-0--" + lower0 + "-1-1011-"
    one = "-0"*a + "1-01" + "0-"*b + "0-01" + lower1
    half(graph, target, "0", zero)
    half(graph, target, "1", one)
    colours = [bits + (p if bits == "0" else q)
               for bits, p, q in zip(target, zero, one, strict=True)]
    require(all(colours[x] != colours[y] for x, y in edges), "full colouring")
    changed = {x for x in range(len(graph)) if left[x] != right[x]}
    runs = [list(range(k)), list(range(second, second+m))]
    require(changed == set(runs[0]+runs[1]), "changed sites")
    require(all(len(graph[x]) == 5 for x in changed), "degree five")
    require(all(target[x] == left[x] for x in set(range(len(graph))) - changed),
            "fixed first bits")

    def odd_forces(v, bit, path):
        # If v also took bit, this five-cycle would need two shades.
        require(len(set(path+[v])) == 5 and len(path) == 4, "odd cycle")
        require(all(w not in changed and left[w] == bit for w in path), "fixed path")
        require(all(w in graph[u] for u, w in zip([v]+path, path+[v])), "cycle edges")
        forced = str(1-int(bit))
        require(target[v] == forced, "forced bit")
        return forced

    def propagate(row, end):
        # The pole rules out two zeros. Two ones would close either
        # a triangle or a monochromatic five-cycle through the south.
        forced = end
        for t in reversed(range(len(row)-1)):
            i, j = row[t:t+2]
            require(graph[i] & changed == set(row[max(0, t-1):t]+[j]), "path neighbours")
            require({north, n+i} <= graph[i] & graph[j], "common flanks")
            if left[n+i] == "0":
                path = [n+i-1, south, n+i+1]
                require(all(left[w] == "1" for w in path), "south track")
                require(all(w in graph[u] for u, w in zip([i]+path, path+[j])), "south detour")
            forced = str(1-int(forced))
            require(target[i] == forced, "forced predecessor")
        require(graph[row[-1]] & changed == {row[-2]}, "last endpoint")

    u, v = k-1, second+m-1
    propagate(runs[0], odd_forces(u, "0", [n+u, n+u+1, u+2, north]))
    propagate(runs[1], odd_forces(v, "1", [n+v-1, south, n+v+1, v+1]))
    dl = sum(x != y for x, y in zip(target, left))
    dr = sum(x != y for x, y in zip(target, right))
    require((dl, dr) == (m, k), "distances from both inputs")
    print("path lengths", k, m, "forced changes", dl, dr, "full witness checked")


if __name__ == "__main__":
    run(1, 1)
    run(3, 2)
    run(10, 11)
