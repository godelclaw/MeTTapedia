import Mettapedia.Combinatorics.WitnessRigidity.ChordLocal

/-!
# Resampling one legal site with a scalar quadratic test
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace
variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}

abbrev e (i : I) := basis (.inl i)
abbrev v (i : I) := basis (.inr i)

abbrev mix {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
    (Q : Quad V Y) (x y : V) := Q x y + Q y x

abbrev side (Q : Quad (Word I) F) (z : Word I) := Q z + Q.flip z

omit [Fintype I] in
theorem local_eq (a : F) (Q : Quad (Word I) F) (i : I) (x : Word I) (p : Letter) :
    a + Q (install i x p) (install i x p) =
      localForm (a+Q x x) (side Q (e i) x) (side Q (v i) x)
        (Q (e i) (e i)) (mix Q (e i) (v i)) (Q (v i) (v i)) p := by
  simp only [localForm,install,e,v,mix,side,map_add,map_smul,LinearMap.add_apply,
    LinearMap.flip_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem local_sq (Q : Quad (Word I) F) (i : I) (x : Word I) (p : Letter) :
    Q (install i x p) (install i x p) =
      localForm (Q x x) (side Q (e i) x) (side Q (v i) x)
        (Q (e i) (e i)) (mix Q (e i) (v i)) (Q (v i) (v i)) p := by
  simpa only [zero_add] using local_eq 0 Q i x p

def clear (i : I) (x : Word I) : Word I :=
  fun k => if k = .inl i ∨ k = .inr i then 0 else x k

omit [Fintype I] in
theorem clean (i : I) :
    (∃ L : Word I →ₗ[F] Word I, ∀ x, L x = clear i x) := by
  refine ⟨{ toFun := clear i, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    funext k
    simp [clear]
    split <;> simp
  intro t x
  funext k
  simp [clear]

theorem reduced (i : I) (f : Word I → F) :
    avg f = avg (fun x => ∑ p, mark p * f (install i (clear i x) p)) := by
  rw [by_letters,by_letters]
  have h := integrate (fun _ : I => mark) i mark_sum (fun w => f (pack I w))
  change (∑ w, mass w * f (pack I w)) = _ at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  have eq : pack I (Function.update x i 0) = clear i (pack I x) := by
    funext k
    rcases k with j|j <;> by_cases g : j = i <;> simp [clear,pack_apply,g]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [pack_update i x p,eq]

omit [Fintype I] in
theorem elsewhere (n : j ≠ i) (x : Word I) (p : Letter) :
    install i (clear i x) p (.inr j) = x (.inr j) ∧
    install i (clear i x) p (.inl j) = x (.inl j) := by
  simp [clear,install,basis,n]

omit [Fintype I] in
theorem installed (i : I) (x : Word I) (p : Letter) :
    install i (clear i x) p (.inl i) = p.1 ∧ install i (clear i x) p (.inr i) = p.2 :=
  ⟨first _ _ _ (by simp [clear]),second _ _ _ (by simp [clear])⟩

theorem t_eval (i : I) (L : Word I →ₗ[F] F) :
    avg (fun x => x (.inl i) * L x) = 0 := by
  apply evaluate i
  intro x z _
  simp_rw [first i x _ z]
  simp only [install,map_add,map_smul,smul_eq_mul]
  exact (by decide : ∀ a b c : F, ∑ p, mark p * (p.1 * (a+p.1*b+p.2*c)) = 0) _ _ _

theorem probe_y (n : j ≠ i) (L : Word I →ₗ[F] F) :
    avg (fun x => x (.inr j) * L (clear i x)) = L (v j) := by
  obtain ⟨R,h⟩ := clean i
  have g : clear i (v j) = v j := by
    funext k
    cases k <;> simp [clear,v,basis,Pi.single_apply]
    rintro rfl
    exact n.symm
  simpa only [LinearMap.comp_apply,h,g,v] using Trace.vertical j (L.comp R)

theorem probe_t (i j : I) (L : Word I →ₗ[F] F) :
    avg (fun x => x (.inl j) * L (clear i x)) = 0 := by
  obtain ⟨R,h⟩ := clean i
  simpa only [LinearMap.comp_apply,h] using t_eval j (L.comp R)

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
