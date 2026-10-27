import FourColor.Chromogram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Exact two-track matching responses require growing memory

A nested matching lies wholly on the top track. The bottom track contains
only skipped ports. Doubled variable bits keep every mixed prefix/suffix
word proper and zero-sum; fixed anchors retain one shared palette.

The exact Gonthier/Emery parser distinguishes all `2^n` variable prefixes
by their matching suffixes. Thus two tracks alone do not imply a fixed
finite state bound for faithful matching responses. This is not a
nonregularity theorem for the strip D-live languages. A sound coarser
repair invariant or a uniform stack-based proof may still exist.
-/

namespace FourColor.KempeTwoTrackMemory

open Color

def letter : Bool → Color
  | false => c2
  | true => c3

def double : List Bool → List Bool
  | [] => []
  | b :: bs => b :: b :: double bs

@[simp] theorem double_length (bs : List Bool) : (double bs).length = 2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [double,List.length_cons,ih]; omega

theorem double_injective : Function.Injective double := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [double]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [double] at h
    | cons y ys =>
      simp only [double,List.cons.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2.2)

def bits (xs : List Bool) := double (false :: true :: xs)
def payload (xs : List Bool) := (bits xs).map letter
def width (n : ℕ) := 2*(n+2)
def diagram (n : ℕ) : Chromogram :=
  List.replicate (width n) .push ++ List.replicate (width n) .pop0 ++
    List.replicate (2*width n) .skip
def ring (xs ys : List Bool) : List Color :=
  payload xs ++ (payload ys).reverse ++ List.replicate (2*width xs.length) c1

@[simp] theorem bits_length (xs : List Bool) : (bits xs).length = width xs.length := by
  simp [bits,width]

private theorem pushes (bs stack : List Bool) (tail : List Color) (g : Chromogram) :
    matchg stack (bs.map letter ++ tail) (List.replicate bs.length .push ++ g) =
      matchg (bs.reverse ++ stack) tail g := by
  induction bs generalizing stack with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simpa [letter,matchg,matchStep,List.replicate_succ,
      List.reverse_cons,List.append_assoc] using
      ih (_ :: stack)

private theorem pops (bs cs : List Bool) (tail : List Color) (g : Chromogram)
    (hlen : bs.length = cs.length) :
    matchg bs (cs.map letter ++ tail) (List.replicate bs.length .pop0 ++ g) =
      (decide (bs=cs) && matchg [] tail g) := by
  induction bs generalizing cs with
  | nil =>
    have hc : cs=[] := List.length_eq_zero_iff.mp hlen.symm
    subst cs
    simp
  | cons b bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hl : bs.length=cs.length := by simpa using hlen
      cases b <;> cases c <;>
        simp [letter,matchStep,List.replicate_succ,ih cs hl,List.cons.injEq]

private theorem skips (n : ℕ) :
    matchg [] (List.replicate n c1) (List.replicate n .skip) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [matchg,matchStep,List.replicate_succ] using ih

private theorem letter_injective : Function.Injective letter := by
  intro x y h
  cases x <;> cases y <;> simp_all [letter]

theorem payload_injective : Function.Injective payload := by
  intro xs ys h
  have hb : bits xs=bits ys := (List.map_injective_iff.mpr letter_injective) h
  have := double_injective hb
  simpa only [List.cons.injEq,true_and] using this

/-- The same nested matching accepts a mixed word exactly when its two
independently supplied payloads agree. -/
theorem match_exact (xs ys : List Bool) (hlen : xs.length = ys.length) :
    matchg [] (ring xs ys) (diagram xs.length) = decide (xs=ys) := by
  have hb : (bits xs).length=(bits ys).length := by simp [hlen]
  have hr : (bits xs).reverse.length=(bits ys).reverse.length := by simpa using hb
  unfold ring diagram payload
  rw [← bits_length xs]
  simp only [List.append_assoc]
  rw [pushes]
  simp only [List.append_nil,← List.map_reverse]
  have hp := pops (bits xs).reverse (bits ys).reverse
    (List.replicate (2*(bits xs).length) c1)
    (List.replicate (2*(bits xs).length) .skip) hr
  simp only [List.length_reverse] at hp
  rw [hp,skips]
  simp only [Bool.and_true,List.reverse_inj]
  congr 1
  exact propext ⟨fun h => payload_injective (congrArg (List.map letter) h),
    fun h => congrArg bits h⟩

private theorem double_sum (bs : List Bool) : ((double bs).map letter).sum = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [double,ih]

private theorem even_sum (c : Color) (n : ℕ) : (List.replicate (2*n) c).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,List.replicate_add,List.sum_append,ih]
    simp

/-- Every mixed candidate remains in the physical proper trace domain,
including the ones rejected by the nested matching. -/
theorem proper_domain (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (ring xs ys).length = 8*(xs.length+2) ∧ (0 : Color) ∉ ring xs ys ∧
      (ring xs ys).sum = 0 := by
  refine ⟨?_,?_,?_⟩
  · simp only [ring,List.length_append,List.length_reverse,payload,List.length_map,
      bits_length,List.length_replicate,width]
    omega
  · have nz (bs : List Bool) : (0 : Color) ∉ bs.map letter := by
      simp only [List.mem_map,not_exists,not_and]
      intro b _ h
      cases b <;> contradiction
    simp only [ring,List.mem_append,not_or,List.mem_reverse]
    exact ⟨⟨nz _,nz _⟩,by simp⟩
  · simp only [ring,List.sum_append,List.sum_reverse,payload,bits,double_sum]
    simpa using even_sum c1 (width xs.length)

theorem balanced_diagram (n : ℕ) : balanced 0 false (diagram n) := by
  let xs := List.replicate n false
  have hm : matchg [] (ring xs xs) (diagram n) := by
    simpa [xs] using match_exact xs xs rfl
  have sum := (proper_domain xs xs rfl).2.2
  simpa only [sum,Color.lo_zero] using (matchg_balanced hm).2

abbrev Column := Color × Color
def leftColumns (xs : List Bool) : List Column := (payload xs).map fun c => (c,c1)
def rightColumns (xs : List Bool) : List Column := (payload xs).reverse.map fun c => (c,c1)
def readRing (cols : List Column) := cols.map Prod.fst ++ (cols.map Prod.snd).reverse

theorem columns_ring (xs ys : List Bool) (hlen : xs.length = ys.length) :
    readRing (leftColumns xs ++ rightColumns ys) = ring xs ys := by
  have hp : (payload xs).length = width xs.length := by simp [payload]
  have hq : (payload ys).length = width xs.length := by simp [payload,hlen]
  simp [readRing,leftColumns,rightColumns,ring,List.map_map,Function.comp_def,
    List.map_const',hp,hq,two_mul]

/-- Normalizing by one shared edge palette cannot identify two of the
anchored prefixes. The first column already fixes two edge colours. -/
theorem palette_prefix_injective (g : EdgePerm) (xs ys : List Bool)
    (same : (leftColumns xs).map (fun p => (g p.1, g p.2)) = leftColumns ys) :
    xs=ys := by
  have first := congrArg (fun cols : List Column => cols.headD (c0,c0)) same
  have fixed : g c2=c2 ∧ g c1=c1 := by
    simpa [leftColumns,payload,bits,double,letter] using first
  have identity : g=EdgePerm.e123 := by
    cases g <;> simp_all [EdgePerm.apply]
  subst g
  have h : leftColumns xs=leftColumns ys := by simpa using same
  have hf := congrArg (List.map Prod.fst) h
  apply payload_injective
  simpa [leftColumns,List.map_map,Function.comp_def] using hf

def run {Q : Type*} (step : Q → Column → Q) (q : Q) (cols : List Column) :=
  cols.foldl step q

@[simp] theorem run_append {Q : Type*} (step : Q → Column → Q) (q : Q)
    (a b : List Column) : run step q (a++b) = run step (run step q a) b :=
  List.foldl_append

/-- Any exact reader, even one specialized to this single length, needs a
different prefix state for each of the `2^n` payloads. -/
theorem prefix_states_injective {Q : Type*} (step : Q → Column → Q) (q : Q)
    (accept : Q → Bool) (n : ℕ)
    (correct : ∀ xs ys : List Bool, xs.length=n → ys.length=n →
      accept (run step q (leftColumns xs ++ rightColumns ys)) =
        matchg [] (readRing (leftColumns xs ++ rightColumns ys)) (diagram n)) :
    Function.Injective (fun x : Fin n → Bool => run step q (leftColumns (List.ofFn x))) := by
  intro x y states
  change run step q (leftColumns (List.ofFn x)) =
    run step q (leftColumns (List.ofFn y)) at states
  have yes := correct (List.ofFn x) (List.ofFn x) (by simp) (by simp)
  have other := correct (List.ofFn y) (List.ofFn x) (by simp) (by simp)
  rw [columns_ring _ _ (by simp)] at yes other
  have mx := match_exact (List.ofFn x) (List.ofFn x) rfl
  have my := match_exact (List.ofFn y) (List.ofFn x) (by simp)
  simp only [List.length_ofFn] at mx my
  rw [mx] at yes
  simp only [decide_true] at yes
  rw [run_append] at yes other
  rw [states] at yes
  rw [yes] at other
  have equal : List.ofFn y=List.ofFn x := of_decide_eq_true (my.symm.trans other.symm)
  exact (List.ofFn_injective equal).symm

theorem state_lower_bound {Q : Type*} [Fintype Q] (step : Q → Column → Q) (q : Q)
    (accept : Q → Bool) (n : ℕ)
    (correct : ∀ xs ys : List Bool, xs.length=n → ys.length=n →
      accept (run step q (leftColumns xs ++ rightColumns ys)) =
        matchg [] (readRing (leftColumns xs ++ rightColumns ys)) (diagram n)) :
    2^n ≤ Fintype.card Q := by
  have bound := Fintype.card_le_of_injective _ (prefix_states_injective step q accept n correct)
  simpa using bound

end FourColor.KempeTwoTrackMemory
