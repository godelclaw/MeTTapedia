import MettapediaFourColor.HexBeltJoin

/-!
# Three replies are sometimes necessary if the oracle promises only the requested rim condition

After two queries to different sides there is no guarantee of a join
by renaming. These are formal replies. A geometric oracle may have
additional structure or allow improving either reply.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {x y : Rim} {a b c d e f g h t m n u v : Ink}

inductive Ask
  | triangle (j : Fin 6)
  | equal (j : Fin 6)

/-- The only promises on a returned rim. -/
def Answer (x : Rim) (q : Ask) := Proper x ∧ match q with
  | .triangle j => Three (rot j x)
  | .equal j => Opp x j

def Ask.shift (q : Ask) (j : Fin 6) : Ask :=
  match q with
  | .triangle k => .triangle (k+j)
  | .equal k => .equal (k+j)

theorem Answer.unshift {j : Fin 6} {q : Ask} (h : Answer x (q.shift j)) : Answer (rot j x) q := by
  refine ⟨h.1.rotated _,?_⟩
  cases q with
  | triangle i =>
    have e : rot i (rot j x) = rot (i+j) x := by
      funext k; simp only [rot,add_comm i j,add_assoc]
    change Three (rot i (rot j x))
    exact e.symm ▸ (show Three (rot (i+j) x) from h.2)
  | equal i =>
    change Opp (rot j x) i
    simpa only [rot,Opp,add_comm i j,add_assoc] using (show Opp x (i+j) from h.2)

private abbrev A : Ink := (0,0)
private abbrev B : Ink := (0,1)
private abbrev C : Ink := (1,0)
private abbrev D : Ink := (1,1)

def fan : Rim := ![A,D,B,D,C,D]
def tight : Rim := ![A,B,C,A,C,B]
def tripleCycle : Rim := ![A,B,C,A,B,C]
def many : Rim := ![A,B,C,A,B,D]

theorem wide_answer (q : Ask) : ∃ x, Answer x q ∧ Wide x := by
  have hw : Wide many := by
    intro z
    rcases fourth (a:=A) (b:=B) (c:=C) (t:=D) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) z with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨5,rfl⟩
  have p : Proper many := by unfold Proper; decide
  cases q with
  | triangle j =>
    exact ⟨rot (-j) many, ⟨p.rotated _, by
      change Three (rot j (rot (-j) many))
      have e : rot j (rot (-j) many) = many := by funext i; simp [rot]
      rw [e]; unfold Three; decide⟩,hw.rotated _⟩
  | equal j =>
    exact ⟨rot (-j) many,⟨p.rotated _, by
      change Opp (rot (-j) many) j
      simp only [Opp,rot,← add_assoc,neg_add_cancel,zero_add]
      rfl⟩,hw.rotated _⟩

theorem period_answer (j : Fin 6) (q : Ask) : Answer (rot j tripleCycle) q := by
  refine ⟨(by unfold Proper; decide : Proper tripleCycle).rotated _,?_⟩
  cases q with
  | triangle i =>
    exact (by unfold Three; decide : ∀ a b, Three (rot a (rot b tripleCycle))) i j
  | equal i => exact (by unfold Opp; decide : ∀ a b, Opp (rot a tripleCycle) b) j i

theorem Together.turn (h : Together x y) (i : Fin 6) : Together (rot i x) (rot i y) := by
  obtain ⟨σ,p⟩ := h
  refine ⟨σ,fun j => ?_⟩
  simpa only [rot,add_assoc] using p (i+j)

theorem fan_block (h : Wide y) : ¬ Together fan y := by
  rintro ⟨σ,p⟩
  obtain ⟨i,e⟩ := h (σ D)
  have f : fan i = D ∨ fan (i+1) = D := by fin_cases i <;> decide
  rcases f with f|f
  · exact (p i).1 ((congrArg σ f).trans e.symm)
  exact (p i).2 ((congrArg σ f).trans e.symm)

theorem tight_block : ¬ Together tight tripleCycle := by
  rintro ⟨σ,p⟩
  have fourth' (z : Ink) (a : z ≠ A) (b : z ≠ B) (c : z ≠ C) : z = D :=
    (((fourth (a:=A) (b:=B) (c:=C) (t:=D) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) z).resolve_left a).resolve_left b).resolve_left c
  have u := fourth' (σ B) (p 0).2 (p 1).1 (p 5).1
  have v := fourth' (σ C) (p 3).2 (p 1).2 (p 2).1
  exact (by decide : B ≠ C) (σ.injective (u.trans v.symm))

theorem first_left (q : Ask) :
    ∃ x, Answer x q ∧ ∀ r, ∃ y, Answer y r ∧ ¬ Together x y := by
  cases q with
  | triangle i =>
    have a : Answer fan (.triangle 0) := by
      exact ⟨by unfold Proper; decide,by change Three (rot 0 fan); unfold Three; decide⟩
    refine ⟨rot (-i) fan,Answer.unshift ?_,fun r => ?_⟩
    · simpa [Ask.shift] using a
    obtain ⟨z,f,h⟩ := wide_answer r
    refine ⟨_,f,fun t => fan_block (h.rotated i) ?_⟩
    have e : rot i (rot (-i) fan) = fan := by funext j; simp [rot]
    rw [← e]; exact t.turn i
  | equal i =>
    have a : Answer tight (.equal 0) := ⟨by unfold Proper; decide,rfl⟩
    refine ⟨rot (-i) tight,Answer.unshift ?_,fun r =>
      ⟨_,period_answer (-i) r,fun t => tight_block ?_⟩⟩
    · simpa [Ask.shift] using a
    have e (z : Rim) : rot i (rot (-i) z) = z := by funext j; simp [rot]
    simpa only [e] using t.turn i

theorem first_right (q : Ask) :
    ∃ y, Answer y q ∧ ∀ r, ∃ x, Answer x r ∧ ¬ Together x y := by
  obtain ⟨y,h,f⟩ := first_left q
  refine ⟨y,h,fun r => ?_⟩
  obtain ⟨z,e,n⟩ := f (r.shift (-1))
  refine ⟨_,e.unshift,fun p => n (Together.cross (-1) ?_)⟩
  have a : rot (-1+1) y = y := by funext i; simp [rot]
  rwa [a]

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
