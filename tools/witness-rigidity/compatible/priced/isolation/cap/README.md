# Exact extension costs with a fixed cap

Start with $m$ distinct binary tests on at least two objects. Columns are distinct, and every two columns have a common positive test. Each test is positive on at most $u=k+1$ objects, $k\ge2$. Keep all old tests. How many more tests with the same cap suffice to realize $00,01,10,11$ on every pair?

## When counting positive incidences is exact

Call an object a **tail** if its column is properly contained in another. Let $T$ count the tails. Every tail needs a new positive test to separate it from at least one larger column. Thus $r$ new tests require $T\le ru$.

[ArrayCapTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapTight.lean) proves the converse for $r\ge3$ whenever, writing $\ell=k(k+1)$,

$$
T\ge4k\ell,\qquad 2k\ell\,m k(k-1)\le (2k\ell+1)T^2 .
$$

This is a finite sufficient condition. The first inequality alone forces $\lceil T/u\rceil\ge3$, so the optimum in this regime is exactly $\lceil T/u\rceil$.

1. Restrict every old test to the tails. Each nonempty test contained a column maximal under inclusion, so the new cap is at most $k$. Removing duplicate rows preserves every inclusion and every distinction between retained columns. Thus $T(T-1)\le mk(k-1)$. See [ArrayCapProject](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapProject.lean).
2. Let $B$ count the tails still lying strictly below another retained column. A column with $w$ positive tests sees at most $1+(k-1)w$ objects there. For each of these $B$ columns, a second object must occur every time, improving the bound to $2+(k-2)w$. Summing gives
   $$kT^2+BT\le mk^2(k-1)+2kT.$$
   The displayed hypotheses now give $\ell B\le T$. See [ArrayCapNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapNeighbors.lean) and [ArrayCapSurplus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSurplus.lean).
3. For each such column, mark it and all its supersets. These fit in any one of its positive tests, so at most $kB\le r$ objects are marked. Place the marked objects in different blocks and fill the remaining slots arbitrarily. See [ArrayCapSpread](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSpread.lean) and [ArrayCapBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapBlocks.lean).
4. Use these blocks as the only added tests. Every missing direction gets a witness because larger columns outside the tails receive no new positives and comparable tails go in different blocks. At least one of the $r$ blocks misses both members of any pair. This supplies $00$ at no additional cost. See [ArrayCapSparse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCapSparse.lean).

For smaller $T$, `coarse` suffices as soon as $T+(u+2)u\le ru$. Group tails by the number of columns above them, including themselves, and split each group into tests of size at most $u$. This separates comparable columns. A blank test supplies $00$.

Run `python3 tight.py` from this directory. The [control](tight.py) checks all 49,550 eligible families on two through four objects. It also modifies a binary triple system to force a single internal inclusion. There are 175,272 old tests, 1,023 tails and cap four. Consecutive groups fail on the forced pair. The separated partition succeeds with exactly 256 new tests.
