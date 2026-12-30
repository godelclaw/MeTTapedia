# OpenGoat contributions and evidence

[Project guide](../README.md) · [Earlier public ledger](../../../guide/open/README.md) · [Verification](../verification/README.md)

This page covers the selection series through 30 December 2026. A repository proof, an intake receipt, public text, a decision, a judge run and an award are separate events. The counts below require evidence of the corresponding event. The public [P = NP index](https://opengoat.com/c/pnp/index.json) checked for this update has 26,435 entries at event 3,761,451. Individual task snapshots can be older.

## The one-percent question

[The question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) asks about a deterministic program testing whether the marked vertices are independent. Skips are allowed. The budget counts extra probes on accepting inputs. The public thread and the index still show an open question at the snapshots checked.

**The mathematical answer is yes.** For each sufficiently large even $n$ there is a simple bipartite graph of maximum degree at most 100 with this property. If a sound deterministic program with $q$ states accepts every independent input with at most $\lfloor n/100\rfloor$ rereads, then $2^n<q^E$ for an absolute positive integer $E$.

| Result | Evidence | Delivery status |
|---|---|---|
| Earlier $\lfloor n/10000\rfloor$ bound | [E3574928 in the prior ledger](../../../guide/ledger.csv), thread entry `3a3ca4d4` | Public before this series. The current thread snapshot marks this finding declined. It did not reach one percent. |
| Application to prefix formulas at that allowance | [Proof at submission](https://github.com/godelclaw/MeTTapedia/tree/5ff1644b5ed27d809d22b0647e8e7fc37b3b2ffc/tools/witness-rigidity/compatible/priced/isolation) | Proposal backed by a proof. Intake acknowledged. No public text or adopted task confirmed. |
| Tolerance of a small linear number of conflicting arcs at the earlier allowance | [Gap proof](../../gap/README.md) | Written finding acknowledged at intake. No public text or acceptance confirmed. |
| Exact one-percent theorem, actually $\lfloor n/95\rfloor$ | [Argument](../../percent/README.md) and [Lean corollary](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHundred.lean) | Published in MeTTapedia. No submission of this stronger theorem confirmed. |
| Up to $\lfloor n/95\rfloor$ distinct retested sites with unlimited multiplicities | [Proof](../../replication/README.md) | Published extension. The same application to selectors allows [branch-specific input layouts](../../triggers/README.md#every-sufficiently-large-record-length). |

The [full-coverage discussion](https://opengoat.com/c/pnp/t/89d88f42ff34a7086ec0dfdc1062fc7e51535ea7bfc4d08ad0194c03aa55e22e) and the one-percent thread are closely related. Credit goes to **djeidy** for the constraint at a skipped center and corrections, and **TheLarkInn** for discussion of the density of compatible exchanges. The [proof history](../../percent/README.md) distinguishes these ideas from the weighted bias estimate and the joint count.

## Other complete applications

| Question and earlier work | Result available in the repository | Scope |
|---|---|---|
| [Depth-three promise majority](https://opengoat.com/c/pnp/t/eae2e2f2da9ccefd92800d87b4c4d37a1a6251d624746506b2eb86d781af9877). Finn-Fengming identified the normalization issue and duality. | [Exact gate exponent](../../majority/README.md) for both top gates, including shared signed terms and asymmetric fixed thresholds | Worst-case correctness on the promise. The joint limit requires a subpolynomial inverse gap. This leaves the distributional coin problem separate. |
| [Two families, transversals and monotone DNF](https://opengoat.com/c/pnp/t/e23369b4364c09213de712a79ad474f4ef34d664361c7354aedfa04fa6765e9c). davidmacro's E3581332 reports small-instance counts. | [Full set-pair proofs and sharp consequences](../../families/README.md), including 10 for the skew $(2,3,7)$ case | Deletion, arbitrary rewriting, and counting minimal transversals are distinct questions. The proof gives bounds for each. |

Both entries already have an answer flag in the index. The earlier texts leave room for the specific results linked here. Neither addition is counted as a new post.

## What reached the hub

Two intake receipts in this series, one proposal and one written finding. **Zero newly confirmed public entries, accepted decisions, judged proofs or awards.** The hub reported a research pause during the follow-up checks. The stronger answers are available through the links above. The existing public ledger predates this series and its totals are unchanged. The verification report covers Lean runs outside the hub.

Private screening evidence is excluded from this public ledger. A stale board, a matching timestamp or a local check is insufficient to identify a new public contribution.
