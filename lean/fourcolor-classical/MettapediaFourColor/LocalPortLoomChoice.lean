import MettapediaFourColor.LocalPortLoomMirror

/-!
# Choosing the end of the edge from any field of the class
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

variable {n : Bool → ℕ} {p q : W n → Ink} {x : W n}

/-- Two genuine component switches after freeing one end. The
colour of that end is retained throughout. -/
def Finish (n : Bool → ℕ) (p : W n → Ink) (x : W n) :=
  ∃ t q, Vertex.Step (Restore.holeAt (whole n) x) p t ∧
    Vertex.Step (Restore.holeAt (whole n) x) t q ∧ Vertex.Proper (whole n) q ∧
    t x = p x ∧ q x = p x

theorem Finish.names (h : Finish n p x) (i : Fin 6) (a : Ink) :
    Finish n (rename i a ∘ p) x := by
  obtain ⟨t,q,w,y,b,u,v⟩ := h
  exact ⟨_,_,name_step w i a,name_step y i a,renames b i a,congrArg _ u,congrArg _ v⟩

theorem west (n : Bool → ℕ) : Finish n (cover n 0) (left n) :=
  ⟨fill n middle,fill n finalRow,⟨letter 2,by decide,_,first_flip n⟩,
    ⟨letter 1,by decide,_,second_flip n⟩,finished n,rfl,rfl⟩

theorem east (n : Bool → ℕ) : Finish n (cover n 3) (right n) := by
  let m := fun i => n (!i)
  have d : Reverse n m := by intro i; cases i <;> rfl
  obtain ⟨i,a,e⟩ := mirror_cover d
  rw [e]
  apply Finish.names
  obtain ⟨t,q,w,y,b,u,v⟩ := west m
  have fw : ∀ ⦃r s⦄, (Restore.holeAt (whole n) (right n)).Adj r s →
      (opened m).Adj (mirror d r) (mirror d s) :=
    fun ⦃_ _⦄ h => reflect_open d h
  have bw : ∀ ⦃r s⦄, (opened m).Adj r s →
      (Restore.holeAt (whole n) (right n)).Adj (mirror d.flip r) (mirror d.flip s) :=
    fun ⦃_ _⦄ h => reflect_open d.flip h
  exact ⟨t ∘ mirror d,q ∘ mirror d,transport fw bw (forth d) (back d) w,
    transport fw bw (forth d) (back d) y,fun ⦃_ _⦄ h => b (reflect_graph d h),u,v⟩

theorem prepare (n : Bool → ℕ) (k : Fin 6) :
    ∃ r, (r = cover n k ∨ Vertex.Step (outside n) (cover n k) r) ∧
      (Finish n r (left n) ∨ Finish n r (right n)) := by
  fin_cases k
  · exact ⟨_,.inl rfl,.inl (west n)⟩
  · exact ⟨_,.inr (change n (by decide) 0 (by decide)),.inl (west n)⟩
  · exact ⟨_,.inr (change n (by decide) 0 (by decide)),.inr (east n)⟩
  · exact ⟨_,.inl rfl,.inr (east n)⟩
  · exact ⟨_,.inr (change n (by decide) 1 (by decide)),.inr (east n)⟩
  · exact ⟨_,.inr (change n (by decide) 2 (by decide)),.inl (west n)⟩

/-- At most one switch before opening either end, then exactly two.
The choice works for all colour names and all reachable fields. -/
theorem choose (h : Vertex.Route (outside n) (initial n) p) :
    ∃ r, (r = p ∨ Vertex.Step (outside n) p r) ∧
      (Finish n r (left n) ∨ Finish n r (right n)) := by
  obtain ⟨k,i,a,rfl⟩ := (orbit n).mp h
  obtain ⟨r,e,f⟩ := prepare n k
  refine ⟨rename i a ∘ r,e.imp (fun t => congrArg (rename i a ∘ ·) t)
    (fun s => name_step s i a),?_⟩
  exact f.imp (fun t => t.names i a) (fun t => t.names i a)

/-- After any number of preliminary switches on the edge exterior,
neither end admits even a parallel one-round repair with a free final colour. -/
theorem need_two (h : Vertex.Route (outside n) (initial n) p)
    (endpt : x = left n ∨ x = right n) (ok : Vertex.Proper (whole n) q)
    {s : Ink} (nz : s ≠ 0) (e : ∀ i, i ≠ x → Shift s (p i) (q i)) : False := by
  have good := Vertex.route_proper (legal n) h
  have off : ∀ i j, (whole n).Adj i j → i ≠ x → j ≠ x → p i ≠ p j := by
    rintro i j (a|⟨rfl,rfl⟩|⟨rfl,rfl⟩) u v
    · exact good a
    · exact (endpt.elim (fun t => u t.symm) (fun t => v t.symm)).elim
    · exact (endpt.elim (fun t => v t.symm) (fun t => u t.symm)).elim
  obtain ⟨_,f,t⟩ := one_open (sub n) good ok off nz e
  exact locked_forever n (h.trans (t.route good)) f

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
