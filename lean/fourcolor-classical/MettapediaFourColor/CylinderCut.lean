import MettapediaFourColor.FiniteCylinder

/- A small colouring rule and a large compatibility table on the very same sphere. -/
namespace FourColor.FiniteCylinder.Cut
open CylinderDarts
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ}

abbrev Word (k : ℕ) := Row k → Bool

def shade (r : Row k) (p : Bool) (i : Column) : Fin 4 :=
  if r.val % 2 = 0 then (if p == (i.val % 2 == 0) then 1 else 0)
  else (if p == (i.val % 2 == 0) then 3 else 2)

def pole (k : ℕ) (b : Bool) : Fin 4 :=
  if b then (if (k+1)%2 = 0 then 2 else 0) else 2

def field (x : Word k) : Vertex k Column → Fin 4
  | .inl (r,i) => shade r (x r) i
  | .inr b => pole k b

def left : Vertex k Column → Prop
  | .inl (_,i) => i.val < 3
  | .inr _ => True

open Classical in
def join (x y : Word k) (v : Vertex k Column) :=
  if left v then field x v else field y v

def Fits (x y : Word k) :=
  ∀ ⦃v w⦄, (graph k).Adj v w → join x y v ≠ join x y w

lemma across (r : Row k) (p q : Bool) :
    shade r p 2 ≠ shade r q 3 ↔ p = q := by
  by_cases e : r.val % 2 = 0 <;> cases p <;> cases q <;> simp [shade,e]

lemma around (r : Row k) (p : Bool) (i : Column) :
    shade r p i ≠ shade r p (cycle i) := by
  by_cases e : r.val % 2 = 0 <;> cases p <;> revert i <;>
    simp only [shade, e, ite_true, ite_false] <;> decide +kernel

lemma band (r : Band k) (p q : Bool) (i j : Column) :
    shade (lower r) p i ≠ shade (upper r) q j := by
  simp only [shade,lower,upper,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

lemma north (p : Bool) (i : Column) : pole k false ≠ shade (0 : Row k) p i := by
  change (2 : Fin 4) ≠ (if p == (i.val % 2 == 0) then 1 else 0)
  split_ifs <;> omega

lemma south (p : Bool) (i : Column) :
    pole k true ≠ shade (Fin.last (k+1) : Row k) p i := by
  simp only [pole,shade,Fin.val_last]
  split_ifs <;> omega

theorem proper (x : Word k) : ∀ ⦃v w⦄, (graph k).Adj v w → field x v ≠ field x w := by
  rintro _ _ ⟨d,rfl,rfl⟩
  change field x (source k cycle d) ≠ field x (source k cycle (flip k cycle d))
  rw [reverse_source_target]
  rcases d with ⟨⟨b,t⟩,i⟩
  rcases b with b|⟨b,r⟩ <;> cases b <;> fin_cases t
  · exact north (x 0) i
  · exact around 0 (x 0) i
  · exact (north (x 0) (cycle i)).symm
  · exact south (x _) (cycle i)
  · exact (around (Fin.last (k+1)) (x _) i).symm
  · exact (south (x _) i).symm
  · exact (around (lower r) (x _) i).symm
  · exact band r (x _) (x _) i i
  · exact (band r (x _) (x _) (cycle i) i).symm
  · exact band r (x _) (x _) (cycle i) i
  · exact around (upper r) (x _) i
  · exact (band r (x _) (x _) (cycle i) (cycle i)).symm

lemma seam (r : Row k) :
    (graph k).Adj (.inl (r,3)) (.inl (r,2)) := by
  by_cases h : r.val < k+1
  · let d : Dart k Column := ((.inr (false,⟨r.val,h⟩),0),2)
    refine ⟨d,rfl,?_⟩
    change source k cycle (flip k cycle d) = _
    rw [reverse_source_target]
    rfl
  · have eq : r = Fin.last (k+1) := Fin.ext (by simp; omega)
    subst r
    let d : Dart k Column := ((.inl true,1),2)
    refine ⟨d,rfl,?_⟩
    change source k cycle (flip k cycle d) = _
    rw [reverse_source_target]
    rfl

theorem exact_cut (x y : Word k) : Fits x y ↔ x = y := by
  constructor
  · intro fit
    funext r
    apply (across r (x r) (y r)).mp
    have ne := (fit (seam r)).symm
    simpa [join,left,field] using ne
  · rintro rfl v w h
    simpa [join] using proper x h

theorem states {Q : Type} [Fintype Q] (encode : Word k → Q)
    (test : Q → Word k → Prop) (sound : ∀ x y, test (encode x) y ↔ Fits x y) :
    2^(k+2) ≤ Fintype.card Q := by
  have inj : Function.Injective encode := by
    intro x y he
    apply (exact_cut x y).mp
    rw [← sound, he, sound, exact_cut]
  simpa [Word,Row,Fintype.card_fun] using Fintype.card_le_of_injective encode inj

theorem short (k : ℕ) : (graph k).Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk (field (fun _ => false)) (fun h => proper _ h)⟩

end
end FourColor.FiniteCylinder.Cut
