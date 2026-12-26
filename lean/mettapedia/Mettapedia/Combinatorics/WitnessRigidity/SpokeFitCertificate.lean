import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitRank
import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitQuad
import Mettapedia.Combinatorics.WitnessRigidity.PetersenLower

/-!
# A rank-21 realization of the Petersen spoke support

The entries 0,1,ω,ω² are stored as digits 0,1,2,3 in row-major order,
least significant first. The kernel checks the support on the original
cycle colourings and the equality of the two-factor product. The
generator four.py also checks the rank by restriction of scalars.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
open Matrix Priced Petersen Finset

abbrev Array2 := ℕ → ℕ → Quad

def table (n z : ℕ) : Array2 :=
  fun i j => Quad.ofCode (z / 4 ^ (i*n+j))

def rect (m n : ℕ) (g : Array2) : Matrix (Fin m) (Fin n) Quad :=
  of (fun i j => g i.val j.val)

def addUp (f : ℕ → Quad) : ℕ → Quad
  | 0 => 0
  | n+1 => addUp f n + f n

theorem addUp_eq (f : ℕ → Quad) (n : ℕ) :
    addUp f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, sum_range_succ]

theorem cells {m n : ℕ} {a b : Fin m → Fin n → Quad}
    (h : (List.finRange m).all fun i => (List.finRange n).all fun j => decide (a i j = b i j)) :
    ∀ i j, a i j = b i j := by
  simpa using h

theorem certify_product {m d n : ℕ} (a b c : Array2)
    (h : ∀ i : Fin m, ∀ j : Fin n, addUp (fun k => a i.val k * b k j.val) d =
      c i.val j.val) : rect m d a * rect d n b = rect m n c := by
  ext i j
  rw [Matrix.mul_apply, show rect m n c i j = c i.val j.val from rfl, ← h, addUp_eq]
  rfl

def target := table 30
  1065053251038730882033086029645761718140562941807913696797511435782123365808831978473173831139092371976225408866581518681031688407337742418898367029368201275962722661637567672279428802019217787227538685717183397417562896130792681479058812647856541902124356532475188000500391788625508892397143014177067181577342923016823638550807483408202401583960668775585151611184657862672042669505768694475094174060755597492754874325662025335655355374581227808580466754173461677483297970125734290892744055506606373669055375430691911778320390081740800

def rows := table 21
  77573535577337557468702412803100615677721816228621394936464628733404163457278368502510112998230769633780296878599718565984009224183127159015792345110016176524687911783374820849431156745035656696219425124710463224919530490497442447006662805599279308561641084029898177573774782766263567055872119836804095941858326488676866494360128669980035600001080215450420896127017005051019264

def cols := table 30
  18522250593203454911562638718747796651290299992490724691170948801345902362165018606487254313022003752865818181603562067391242248690379085427991848003732591613063931431043246150071539728775644615157360096121965665718896334041956324425314962315060918399180294315550835530833589327462705426643737442852370363051089743136218654793013803450372038253075637550968574613190210170994556929

def weighted := rect 30 30 target
def U := rect 30 21 rows
def V := rect 21 30 cols

theorem weighted_fits : Fits edge weighted := by
  have h : (List.finRange 30).all fun i => (List.finRange 30).all fun j =>
      decide (weighted i j ≠ 0 ↔ edge i j) := by decide +kernel
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))

set_option maxHeartbeats 3200000 in
theorem factorization : U * V = weighted := by
  apply certify_product
  apply cells
  decide +kernel

theorem weighted_rank : weighted.rank = 21 := by
  refine le_antisymm ?_ (rank_lower weighted_fits triangular21)
  rw [← factorization]
  exact (rank_mul_le_left U V).trans (rank_le_width U)

theorem minimum {K : Type*} [Field K] (A : Matrix Idx Idx K) (fit : Fits edge A) :
    weighted.rank ≤ A.rank := by
  rw [weighted_rank]
  exact rank_lower fit triangular21

theorem triangular_bound {n : ℕ} (h : Triangular edge univ n) : n ≤ 21 :=
  (rank_lower weighted_fits h).trans_eq weighted_rank

theorem width_bound {P : Type*} [LinearOrder P] (p : Idx → P) :
    width edge (fixed p) univ ≤ 21 :=
  (ordered_bound weighted_fits p).trans_eq weighted_rank

theorem five_optimal : ∃ p : Idx → Fin 5, width edge (fixed p) univ = 21 := by
  obtain ⟨p, h⟩ := priced21
  exact ⟨p, le_antisymm (width_bound p) h⟩

end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
