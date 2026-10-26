/* Constructor eligibility in an RSST limited part.
 * This file is original instrumentation, not part of the RSST checker.
 * Exact diamond fits retain the checker's lower-degree stack branches.
 * Wheel closure requires fixed degrees and a complete known cyclic star.
 * The program experiment does not establish a Lean checker-soundness theorem.
 */
#include <string.h>

static FILE *fo_trace;
static long fo_event_number, fo_call_number;
static int fo_ready, fo_wide, fo_allow[CONFS], fo_initialized;

static void fo_initialize(void)
{
    const char *path = getenv("CONSTRUCTOR_TRACE");
    const char *mode = getenv("CONSTRUCTOR_MODE");
    const char *allowed = getenv("CONSTRUCTOR_ALLOWED");
    int i;
    if (fo_initialized) return;
    fo_initialized = 1;
    if (!path || !(fo_trace = fopen(path, "w"))) exit(91);
    fo_ready = mode && (!strcmp(mode, "ready") || !strcmp(mode, "ready-wide"));
    fo_wide = mode && !strcmp(mode, "ready-wide");
    for (i = 0; i < CONFS; ++i) fo_allow[i] = allowed == NULL;
    if (allowed) {
        FILE *f = fopen(allowed, "r");
        if (!f) exit(92);
        while (fscanf(f, "%d", &i) == 1) {
            if (i < 1 || i > 633) exit(93);
            fo_allow[i - 1] = 1;
        }
        fclose(f);
    }
    setvbuf(fo_trace, NULL, _IOFBF, 1048576);
}

static void fo_triangle(tp_adjmat adj, int a, int b, int c)
{
    adj[a][b] = c;
    adj[b][c] = a;
    adj[c][a] = b;
}

/* Only fixed-owner fans contribute triangles. A fan drawn at an upper
 * bound need not exist at smaller actual degrees. Index zero is a vertex. */
static void fo_trusted_adjacency(tp_axle *A, tp_adjmat adj)
{
    int d = A->low[0], i, j, previous, a, b, chain[5], count, k;
    for (i = 0; i < CARTVERT; ++i)
        for (j = 0; j < CARTVERT; ++j) adj[i][j] = -1;
    for (i = 1; i <= d; ++i) {
        previous = i == 1 ? d : i - 1;
        fo_triangle(adj, 0, previous, i);
        fo_triangle(adj, i, previous, d + previous);
        if (A->low[i] != A->upp[i] || A->upp[i] >= 9) continue;
        a = i == 1 ? 2 * d : d + i - 1;
        b = d + i;
        chain[0] = a;
        count = 1;
        for (k = 0; k < A->upp[i] - 5; ++k)
            chain[count++] = (k + 2) * d + i;
        chain[count++] = b;
        for (j = 1; j < count; ++j)
            fo_triangle(adj, i, chain[j - 1], chain[j]);
    }
}

static int fo_paired(const int *word, int n, int *pair_starts)
{
    int rotation, used, k, i, count;
    /* Try each cut of the cycle; every run of fives must tile by pairs. */
    for (rotation = 0; rotation < n; ++rotation) {
        used = count = 0;
        while (used < n) {
            i = (rotation + used) % n;
            if (word[i] == 6) { ++used; continue; }
            k = (i + 1) % n;
            if (word[i] != 5 || word[k] != 5 || used + 2 > n) break;
            pair_starts[count++] = i;
            used += 2;
        }
        if (used == n) return count;
    }
    return -1;
}

/* Return one complete fixed-degree wheel, preferring ring <=14.
 * The full native theorem supplies the independent hats and planar quotient;
 * no arbitrary exterior nonedges are inferred from a partial adjacency. */
static int fo_wheel(tp_axle *A, tp_adjmat adj,
                    int *hub, int *degree, int *pairs, int *ring)
{
    int d = A->low[0], x, y, n, m, start, next, count, j, marks[11];
    int neighbours[11], word[11], seen[CARTVERT], found = 0;
    for (x = 0; x <= 5 * d; ++x) {
        n = A->low[x];
        if (n != A->upp[x] || n < 6 || n > 10 || n % 2) continue;
        count = 0;
        for (y = 0; y <= 5 * d; ++y)
            if (adj[x][y] >= 0 || adj[y][x] >= 0) {
                if (count >= n) { ++count; break; }
                neighbours[count++] = y;
            }
        if (count != n) continue;
        memset(seen, 0, sizeof(seen));
        start = neighbours[0];
        y = start;
        for (j = 0; j < n; ++j) {
            if (y < 0 || y >= CARTVERT || seen[y]) break;
            seen[y] = 1;
            if (A->low[y] != A->upp[y] ||
                (A->low[y] != 5 && A->low[y] != 6)) break;
            word[j] = A->low[y];
            next = adj[x][y];
            if (next < 0) break;
            y = next;
        }
        if (j != n || y != start) continue;
        m = fo_paired(word, n, marks);
        if (m < 0) continue;
        if (found && 2 * (n - m) > 14) continue;
        *hub = x; *degree = n; *pairs = m; *ring = 2 * (n - m);
        found = 1;
        if (*ring <= 14) return 1;
    }
    return found;
}

static int fo_fixed(tp_axle *A, int v, int degree)
{
    return v >= 0 && A->low[v] == degree && A->upp[v] == degree;
}

/* These are the face-length hypotheses of PentagonalDiamondFaceReduction,
 * MixedDiamondFaceReduction, and JointDiamondFaceClearance. The last module
 * derives BoundaryClear; it is not an additional oracle assumption. */
static int fo_face_diamonds(tp_axle *A, tp_adjmat adj)
{
    int d = A->low[0], x, y, z, j, count, start, a, b, word[5], bits = 0;
    for (x = 0; x <= 5 * d; ++x) {
        if (fo_fixed(A, x, 5)) {
            count = 0; start = -1;
            for (y = 0; y <= 5 * d; ++y)
                if (adj[x][y] >= 0 || adj[y][x] >= 0) {
                    ++count;
                    if (start < 0) start = y;
                }
            if (count != 5) continue;
            y = start;
            for (j = 0; j < 5; ++j) {
                if (y < 0 || y > 5 * d) break;
                word[j] = A->low[y] == A->upp[y] ? A->low[y] : -1;
                y = adj[x][y];
                if (y == start && j != 4) break;
            }
            if (j != 5 || y != start) continue;
            for (j = 0; j < 5; ++j) {
                a = word[j]; b = word[(j + 1) % 5]; z = word[(j + 2) % 5];
                if (a == 5 && b == 5 && z == 5) bits |= 1;
                if (a == 5 && b == 6 && z == 5) bits |= 2;
            }
        }
        if (fo_fixed(A, x, 6))
            for (y = x + 1; y <= 5 * d; ++y)
                if (fo_fixed(A, y, 6)) {
                    a = adj[x][y]; b = adj[y][x];
                    if (a != b && fo_fixed(A, a, 5) && fo_fixed(A, b, 5)) bits |= 4;
                }
    }
    return bits;
}

/* A full theta occurrence needs complete active stars. In a limited part
 * those can be tested without pretending boundary degrees specify the
 * missing exterior. Count the smallest induced theta and a mandatory
 * rigid-rigid edge obstructing its quotient. Larger candidates would need
 * additional known active vertices; the report records the exact scope. */
static void fo_theta_probe(tp_axle *A, tp_adjmat adj, int *candidates, int *blocked)
{
    int d = A->low[0], u, v, a, b, x, y, count;
    int complete[CARTVERT], rigid[CARTVERT];
    *candidates = *blocked = 0;
    memset(complete, 0, sizeof(complete));
    for (u = 0; u <= 5 * d; ++u) {
        if (A->low[u] != A->upp[u] || A->upp[u] >= INFTY) continue;
        count = 0;
        for (v = 0; v <= 5 * d; ++v)
            count += adj[u][v] >= 0 || adj[v][u] >= 0;
        complete[u] = count == A->low[u];
        /* Check the domain used to exhaust the theta candidates: every
         * complete known star is the hub or a spoke. In their induced
         * wheel, a theta has four vertices (the hub and three spokes).
         * Any larger active theta would give the hub degree >=4. */
        if (complete[u] && u > d) exit(95);
    }
    for (u = 0; u <= 5 * d; ++u) if (complete[u])
        for (v = u + 1; v <= 5 * d; ++v) if (complete[v] && adj[u][v] >= 0)
            for (a = 0; a <= 5 * d; ++a)
                if (complete[a] && adj[u][a] >= 0 && adj[v][a] >= 0)
                    for (b = a + 1; b <= 5 * d; ++b)
                        if (complete[b] && adj[u][b] >= 0 && adj[v][b] >= 0 &&
                            adj[a][b] < 0 && adj[b][a] < 0) {
                            ++*candidates;
                            memset(rigid, 0, sizeof(rigid));
                            for (x = 0; x <= 5 * d; ++x)
                                if (x != u && x != v && x != a && x != b)
                                    rigid[x] = adj[u][x] >= 0 || adj[v][x] >= 0;
                            for (x = 0; x <= 5 * d; ++x) if (rigid[x])
                                for (y = x + 1; y <= 5 * d; ++y)
                                    if (rigid[y] && (adj[x][y] >= 0 || adj[y][x] >= 0))
                                        goto theta_blocked;
                            continue;
                        theta_blocked:
                            ++*blocked;
                        }
}

static int fo_select(tp_axle *A, tp_adjmat adj, tp_edgelist edges,
                     tp_question *questions, tp_confmat *configs,
                     tp_vertices image, int total, int line, int top)
{
    int hits[CONFS], h, count = 0, chosen = total, hub = -1;
    int degree = 0, pairs = 0, ring = 0, wheel, i, d = A->low[0];
    int face_diamonds, theta_candidates, theta_blocked;
    static tp_adjmat trusted;
    static tp_vertices scratch;
    fo_initialize();
    ++fo_event_number;
    if (top) ++fo_call_number;
    fo_trusted_adjacency(A, trusted);
    wheel = fo_wheel(A, trusted, &hub, &degree, &pairs, &ring);
    face_diamonds = fo_face_diamonds(A, trusted);
    fo_theta_probe(A, trusted, &theta_candidates, &theta_blocked);
    for (h = 0; h < total; ++h)
        if (SubConf(adj, A->upp, questions[h], edges, scratch)) {
            hits[count++] = h;
            /* Validate every admitted diamond alternative, not just the
             * alternative selected by the original first-fit policy. */
            if (h < 4 && configs) CheckIso(configs[h], A, scratch, line);
            if (chosen == total && (fo_allow[h] || (fo_ready && h < 4)))
                chosen = h;
        }
    if (fo_ready && wheel && (ring <= 14 || fo_wide)) chosen = -2;
    else if (fo_ready && face_diamonds) chosen = -3;
    fprintf(fo_trace, "%ld\t%ld\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t",
            fo_event_number, fo_call_number, line, top, hub, degree, pairs, ring,
            chosen == total ? -1 : (chosen < 0 ? chosen : chosen + 1),
            face_diamonds, theta_candidates, theta_blocked);
    for (i = 0; i < count; ++i)
        fprintf(fo_trace, "%s%d", i ? "," : "", hits[i] + 1);
    fputc('\t', fo_trace);
    for (i = 0; i <= 5 * d; ++i)
        fprintf(fo_trace, "%s%d:%d", i ? "," : "", A->low[i], A->upp[i]);
    fputc('\n', fo_trace);
    if (chosen >= 0 && chosen < total)
        if (!SubConf(adj, A->upp, questions[chosen], edges, image)) exit(94);
    return chosen;
}
