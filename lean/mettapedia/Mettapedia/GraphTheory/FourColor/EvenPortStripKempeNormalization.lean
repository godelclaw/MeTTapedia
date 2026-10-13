import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # Physical Kempe normalization of an even open strip

A path has two joining incidences at each end and one exposed incidence at
each intermediate vertex. Equal end-edge colours allow three saturated
switches confined to the path. The complete attached exterior stays fixed.
This is a subclass of exterior repair, not a supply theorem for arbitrary
planar maps or fullerenes.
-/

namespace Mettapedia.GraphTheory.FourColor.EvenPortStripKempeNormalization

attribute [local instance] Classical.propDecidable

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb PortTangleKempeHistory
open GoertzelV24HexagonPairingTargetAwareBoundary

/-- `n` exposed ports along the interior of a path of `n+1` edges. -/
def strip (n : Nat) : PortTangle (Fin (n+2)) (Fin (n+1) × Bool) (Fin 4 ⊕ Fin n) where
  vert
    | .inl (e,false) => e.castSucc
    | .inl (e,true) => e.succ
    | .inr (.inl p) => if p.val < 2 then 0 else Fin.last (n+1)
    | .inr (.inr p) => ⟨p.val+1, by omega⟩
  alpha := fun (e,b) => (e,!b)
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp
  no_self_loops := by
    rintro ⟨e,b⟩; cases b <;> simp only [Bool.not_false, Bool.not_true]
    all_goals
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega

variable {V I : Type} (E : PortTangle V I (Empty ⊕ Fin 4)) (n : Nat)

abbrev Attached := series E (strip n)
abbrev Dart := ((I ⊕ (Fin (n+1) × Bool)) ⊕ (Fin 4 ⊕ Fin 4)) ⊕ (Empty ⊕ Fin n)

def pathDart (e : Fin (n+1)) (b : Bool) : Dart (I := I) n :=
  .inl (.inl (.inr (e,b)))

def edgeColor (c : Coloring (Attached E n)) (e : Fin (n+1)) : Color :=
  c.color (pathDart n e false)

theorem pathDart_color (c : Coloring (Attached E n)) (e : Fin (n+1)) (b : Bool) :
    c.color (pathDart n e b) = edgeColor E n c e := by
  cases b
  · rfl
  · exact c.invariant (.inl (.inr (e,false)))

theorem pathDart_vertex (e : Fin (n+1)) (b : Bool) :
    (Attached E n).vert (pathDart n e b) =
      .inr ⟨e.val + if b then 1 else 0, by cases b <;> simp <;> omega⟩ := by
  cases b <;> rfl

/-- A phase fixes its preferred edge parity by changing `b` into `a`.
On the other parity it changes `a` into `b`. -/
def badEdge (c : Coloring (Attached E n)) (r : Nat) (a b : Color)
    (e : Fin (n+1)) : Prop :=
  if e.val % 2 = r then edgeColor E n c e = b else edgeColor E n c e = a

def marked (c : Coloring (Attached E n)) (r : Nat) (a b : Color)
    (v : V ⊕ Fin (n+2)) : Prop :=
  ∃ e : Fin (n+1), badEdge E n c r a b e ∧
    (v = (Attached E n).vert (pathDart n e false) ∨
     v = (Attached E n).vert (pathDart n e true))

def selected (c : Coloring (Attached E n)) (r : Nat) (a b : Color)
    (pair : TaitColorPair) (d : Dart (I := I) n) : Prop :=
  pairActiveDart c pair d ∧ marked E n c r a b ((Attached E n).vert d)

private theorem active_distinct (a b x y : Color)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hne : x ≠ y) :
    (x = a ↔ y = b) ∧ (x = b ↔ y = a) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals aesop

private theorem badEdge_active (c : Coloring (Attached E n)) (r : Nat) (a b : Color)
    (pair : TaitColorPair) (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    {e : Fin (n+1)} (h : badEdge E n c r a b e) :
    pairActiveColor pair (edgeColor E n c e) := by
  apply (hp _).2
  unfold badEdge at h
  split_ifs at h <;> simp [h]

/-- At either end of an active path edge, marking is exactly that edge's
wrong-parity predicate. This is the saturation argument. -/
theorem marked_path_iff (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (e : Fin (n+1)) (side : Bool)
    (he : pairActiveColor pair (edgeColor E n c e)) :
    marked E n c r a b ((Attached E n).vert (pathDart n e side)) ↔
      badEdge E n c r a b e := by
  constructor
  · rintro ⟨f,hf,hv⟩
    by_cases eq : e = f
    · simpa [eq] using hf
    have hfactive := badEdge_active E n c r a b pair hp hf
    have adjacent : e.val+1 = f.val ∨ f.val+1 = e.val := by
      rcases hv with hv | hv
      all_goals
        rw [pathDart_vertex, pathDart_vertex] at hv
        have val := congrArg (fun v => match v with | .inl _ => 0 | .inr i => i.val) hv
        have ne : e.val ≠ f.val := fun h => eq (Fin.ext h)
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at val <;> omega
    have ne : edgeColor E n c e ≠ edgeColor E n c f := by
      rcases hv with hv | hv
      · have h := proper.2 (pathDart n e side) (pathDart n f false) hv
          (by intro h; cases side <;> simp_all [pathDart])
        simpa only [pathDart_color] using h
      · have h := proper.2 (pathDart n e side) (pathDart n f true) hv
          (by intro h; cases side <;> simp_all [pathDart])
        simpa only [pathDart_color] using h
    have colors := active_distinct a b _ _ ((hp _).1 he) ((hp _).1 hfactive) ne
    have parity : (e.val % 2 = r) ↔ ¬ f.val % 2 = r := by
      rcases adjacent with h | h <;> omega
    unfold badEdge at hf ⊢
    by_cases ep : e.val % 2 = r
    · have fp := (parity.1 ep)
      simp only [ep, fp, ↓reduceIte] at hf ⊢
      exact colors.2.mpr hf
    · have fp : f.val % 2 = r := by
        by_contra h; exact ep (parity.2 h)
      simp only [ep, fp, ↓reduceIte] at hf ⊢
      exact colors.1.mpr hf
  · intro h
    refine ⟨e,h,?_⟩
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem marked_base (c : Coloring (Attached E n)) (r : Nat) (a b : Color) (v : V) :
    ¬ marked E n c r a b (.inl v) := by
  rintro ⟨e,_,h | h⟩ <;> rw [pathDart_vertex] at h <;> cases h

theorem marked_end (c : Coloring (Attached E n)) (r : Nat) (a b : Color)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n))
    (v : Fin (n+2)) (hend : v.val = 0 ∨ v.val = n+1) :
    ¬marked E n c r a b (.inr v) := by
  rintro ⟨e,he,h | h⟩
  all_goals
    rw [pathDart_vertex] at h
    have val := congrArg (fun v => match v with | .inl _ => 0 | .inr i => i.val) h
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at val
    rcases hend with hv | hv
    · have e0 : e = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hfirst (e0 ▸ he)
    · have en : e = Fin.last n := Fin.ext (by simp; omega)
      exact hlast (en ▸ he)

theorem selected_path_iff (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (e : Fin (n+1)) (side : Bool) :
    selected E n c r a b pair (pathDart n e side) ↔ badEdge E n c r a b e := by
  constructor
  · rintro ⟨ha,hm⟩
    have he : pairActiveColor pair (edgeColor E n c e) := by
      simpa only [pairActiveDart, pathDart_color] using ha
    exact (marked_path_iff E n c proper r hr a b pair hp e side he).1 hm
  · intro he
    have ha := badEdge_active E n c r a b pair hp he
    exact ⟨by simpa only [pairActiveDart, pathDart_color] using ha,
      (marked_path_iff E n c proper r hr a b pair hp e side ha).2 he⟩

/-- Each phase selects whole current components, and none crosses a joining
edge. No assumption about the exterior's Kempe classes is used. -/
theorem phase_region (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n)) :
    KempeRegion (Attached E n) c pair (selected E n c r a b pair) where
  active _ h := h.1
  vertex_closed first second hfirst hsecond vertex := by
    simp only [selected, hfirst, hsecond, true_and, vertex]
  alpha_closed dart := by
    rcases dart with ((i | ⟨e,side⟩) | (j | j))
    · change (pairActiveDart c pair _ ∧ marked E n c r a b (.inl _)) ↔
        (pairActiveDart c pair _ ∧ marked E n c r a b (.inl _))
      simp [marked_base]
    · change selected E n c r a b pair (pathDart n e (!side)) ↔
        selected E n c r a b pair (pathDart n e side)
      rw [selected_path_iff E n c proper r hr a b pair hp,
          selected_path_iff E n c proper r hr a b pair hp]
    · change (pairActiveDart c pair _ ∧
        marked E n c r a b (.inr (if j.val < 2 then 0 else Fin.last (n+1)))) ↔
        (pairActiveDart c pair _ ∧ marked E n c r a b (.inl _))
      have he : ¬marked E n c r a b
          (.inr (if j.val < 2 then 0 else Fin.last (n+1))) := by
        apply marked_end E n c r a b hfirst hlast
        split_ifs <;> simp
      simp only [Nat.lt_succ_iff] at he
      simp [he, marked_base]
    · change (pairActiveDart c pair _ ∧ marked E n c r a b (.inl _)) ↔
        (pairActiveDart c pair _ ∧
        marked E n c r a b (.inr (if j.val < 2 then 0 else Fin.last (n+1))))
      have he : ¬marked E n c r a b
          (.inr (if j.val < 2 then 0 else Fin.last (n+1))) := by
        apply marked_end E n c r a b hfirst hlast
        split_ifs <;> simp
      simp only [Nat.lt_succ_iff] at he
      simp [he, marked_base]

noncomputable def phase (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n)) : Coloring (Attached E n) := by
  classical
  exact switchRegion (Attached E n) c pair (selected E n c r a b pair)
    (phase_region E n c proper r hr a b pair hp hfirst hlast)

theorem phase_history (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n)) :
    History (Attached E n) c (phase E n c proper r hr a b pair hp hfirst hlast) := by
  classical
  exact .step (.nil _) pair _ (phase_region E n c proper r hr a b pair hp hfirst hlast)

theorem phase_edge (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n)) (e : Fin (n+1)) :
    edgeColor E n (phase E n c proper r hr a b pair hp hfirst hlast) e =
      if badEdge E n c r a b e then
        Color.swap pair.colors.1 pair.colors.2 (edgeColor E n c e)
      else edgeColor E n c e := by
  classical
  simp only [edgeColor, phase, switchRegion,
    selected_path_iff E n c proper r hr a b pair hp]

theorem phase_retains_exterior (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n)) :
    restrict₁ E (strip n) (phase E n c proper r hr a b pair hp hfirst hlast) =
      restrict₁ E (strip n) c := by
  classical
  apply Coloring.ext'
  funext dart
  have h : ¬selected E n c r a b pair (emb₁ dart) := by
    intro h
    apply marked_base E n c r a b (E.vert dart)
    have hm := h.2
    change marked E n c r a b (seriesVert E (strip n) (emb₁ dart)) at hm
    rwa [vert_emb₁] at hm
  change (phase E n c proper r hr a b pair hp hfirst hlast).color (emb₁ dart) =
    c.color (emb₁ dart)
  exact switchRegion_color_of_not_mem _ _ _ _ _ h

/-- The three nonzero colours supply a palette with no geometric assumption. -/
theorem palette_exists (a : Color) (ha : a ≠ 0) :
    ∃ b z, ProperColorTriple a b z := by
  rcases eq_zero_or_eq_red_or_eq_blue_or_eq_purple a with h | h | h | h
  · exact (ha h).elim
  · subst a; exact ⟨blue,purple,by decide +kernel⟩
  · subst a; exact ⟨red,purple,by decide +kernel⟩
  · subst a; exact ⟨red,blue,by decide +kernel⟩

theorem palette_exhaustive (a b z x : Color) (h : ProperColorTriple a b z)
    (hx : x ≠ 0) : x = a ∨ x = b ∨ x = z := by
  have finite : ∀ a b z x : Color, ProperColorTriple a b z → x ≠ 0 →
      x = a ∨ x = b ∨ x = z := by
    unfold ProperColorTriple
    decide +kernel
  exact finite a b z x h hx

attribute [-instance] Classical.propDecidable in
theorem pair_exists (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ pair : TaitColorPair,
      (∀ x, pairActiveColor pair x ↔ x = a ∨ x = b) ∧
      Color.swap pair.colors.1 pair.colors.2 b = a ∧
      Color.swap pair.colors.1 pair.colors.2 a = b := by
  rcases eq_zero_or_eq_red_or_eq_blue_or_eq_purple a with rfl | rfl | rfl | rfl
  all_goals rcases eq_zero_or_eq_red_or_eq_blue_or_eq_purple b with rfl | rfl | rfl | rfl
  all_goals try (first | exact (ha rfl).elim | exact (hb rfl).elim | exact (hab rfl).elim)
  all_goals first
    | exact ⟨.redBlue, by simp only [pairActiveColor,Color.twoColor,Set.mem_ofPred_eq]; decide +kernel⟩
    | exact ⟨.redPurple, by simp only [pairActiveColor,Color.twoColor,Set.mem_ofPred_eq]; decide +kernel⟩
    | exact ⟨.bluePurple, by simp only [pairActiveColor,Color.twoColor,Set.mem_ofPred_eq]; decide +kernel⟩

theorem phase_preferred (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n))
    (swap : Color.swap pair.colors.1 pair.colors.2 b = a)
    (e : Fin (n+1)) (he : e.val % 2 = r) :
    edgeColor E n (phase E n c proper r hr a b pair hp hfirst hlast) e =
      if edgeColor E n c e = b then a else edgeColor E n c e := by
  rw [phase_edge]
  simp only [badEdge, he, ↓reduceIte]
  by_cases hb : edgeColor E n c e = b <;> simp [hb, swap]

theorem phase_good_edge (c : Coloring (Attached E n)) (proper : IsProper c)
    (r : Nat) (hr : r < 2) (a b : Color) (pair : TaitColorPair)
    (hp : ∀ x, pairActiveColor pair x ↔ x = a ∨ x = b)
    (hfirst : ¬badEdge E n c r a b 0)
    (hlast : ¬badEdge E n c r a b (Fin.last n))
    (e : Fin (n+1)) (he : ¬badEdge E n c r a b e) :
    edgeColor E n (phase E n c proper r hr a b pair hp hfirst hlast) e =
      edgeColor E n c e := by
  rw [phase_edge]; simp [he]

theorem adjacent_colors_ne (c : Coloring (Attached E n)) (proper : IsProper c)
    (e f : Fin (n+1)) (next : e.val+1 = f.val) :
    edgeColor E n c e ≠ edgeColor E n c f := by
  have h := proper.2 (pathDart n e true) (pathDart n f false)
    (by rw [pathDart_vertex, pathDart_vertex]; congr 1; apply Fin.ext; simpa using next)
    (by simp [pathDart])
  simpa only [pathDart_color] using h

/-- Three actual saturated switches normalize every even strip with equal
end-edge colours. The original exterior's complete field is retained. -/
theorem normalize (c : Coloring (Attached E n)) (proper : IsProper c)
    (even : n % 2 = 0) (ends : edgeColor E n c (Fin.last n) = edgeColor E n c 0) :
    ∃ last : Coloring (Attached E n), ∃ a b z : Color,
      ProperColorTriple a b z ∧ History (Attached E n) c last ∧ IsProper last ∧
      restrict₁ E (strip n) last = restrict₁ E (strip n) c ∧
      (∀ e, edgeColor E n last e = if e.val % 2 = 0 then a else b) ∧
      (∀ p : Fin n, word last (.inr p) = z) := by
  let a := edgeColor E n c 0
  have ha : a ≠ 0 := proper.1 _
  obtain ⟨b,z,palette⟩ := palette_exists a ha
  have hab : a ≠ b := palette.2.2.2.1
  have haz : a ≠ z := palette.2.2.2.2.1
  have hbz : b ≠ z := palette.2.2.2.2.2
  obtain ⟨ab,habActive,habSwap,_⟩ := pair_exists a b ha palette.2.1 hab
  obtain ⟨az,hazActive,hazSwap,_⟩ := pair_exists a z ha palette.2.2.1 haz
  obtain ⟨bz,hbzActive,hbzSwap,_⟩ := pair_exists b z palette.2.1 palette.2.2.1 hbz
  have first₁ : ¬badEdge E n c 0 a b 0 := by
    simp [badEdge, a, hab]
  have end₁ : ¬badEdge E n c 0 a b (Fin.last n) := by
    simp [badEdge, even, ends, ← show a = edgeColor E n c 0 from rfl, hab]
  let c₁ := phase E n c proper 0 (by omega) a b ab habActive first₁ end₁
  have history₁ : History (Attached E n) c c₁ := phase_history E n c proper _ _ _ _ _ _ _ _
  have proper₁ := History.isProper (Attached E n) history₁ proper
  have c₁first : edgeColor E n c₁ 0 = a := phase_good_edge E n c proper _ _ _ _ _ _ _ _ _ first₁
  have c₁end : edgeColor E n c₁ (Fin.last n) = a := by
    rw [phase_good_edge E n c proper _ _ _ _ _ _ _ _ _ end₁, ends]
  have no_b (e : Fin (n+1)) (he : e.val % 2 = 0) : edgeColor E n c₁ e ≠ b := by
    rw [phase_preferred E n c proper _ _ _ _ _ _ _ _ habSwap e he]
    split_ifs with h
    · exact hab
    · exact h
  have first₂ : ¬badEdge E n c₁ 0 a z 0 := by simp [badEdge,c₁first,haz]
  have end₂ : ¬badEdge E n c₁ 0 a z (Fin.last n) := by simp [badEdge,even,c₁end,haz]
  let c₂ := phase E n c₁ proper₁ 0 (by omega) a z az hazActive first₂ end₂
  have history₂ : History (Attached E n) c₁ c₂ := phase_history E n c₁ proper₁ _ _ _ _ _ _ _ _
  have proper₂ := History.isProper (Attached E n) history₂ proper₁
  have evens (e : Fin (n+1)) (he : e.val % 2 = 0) : edgeColor E n c₂ e = a := by
    have possibilities := palette_exhaustive a b z (edgeColor E n c₁ e) palette (proper₁.1 _)
    rw [phase_preferred E n c₁ proper₁ _ _ _ _ _ _ _ _ hazSwap e he]
    rcases possibilities with h | h | h
    · simp [h,haz]
    · exact (no_b e he h).elim
    · simp [h]
  have first₃ : ¬badEdge E n c₂ 1 b z 0 := by
    simp [badEdge,evens 0 (by simp),hab]
  have end₃ : ¬badEdge E n c₂ 1 b z (Fin.last n) := by
    simp [badEdge,even,evens (Fin.last n) even,hab]
  let c₃ := phase E n c₂ proper₂ 1 (by omega) b z bz hbzActive first₃ end₃
  have history₃ : History (Attached E n) c₂ c₃ := phase_history E n c₂ proper₂ _ _ _ _ _ _ _ _
  have proper₃ := History.isProper (Attached E n) history₃ proper₂
  have finalEdges (e : Fin (n+1)) :
      edgeColor E n c₃ e = if e.val % 2 = 0 then a else b := by
    by_cases he : e.val % 2 = 0
    · have good : ¬badEdge E n c₂ 1 b z e := by simp [badEdge,he,evens e he,hab]
      rw [phase_good_edge E n c₂ proper₂ _ _ _ _ _ _ _ _ e good]
      simp [he,evens e he]
    · have odd : e.val % 2 = 1 := by omega
      let before : Fin (n+1) := ⟨e.val-1,by omega⟩
      have prev : before.val+1 = e.val := by dsimp [before]; omega
      have prevEven : before.val % 2 = 0 := by dsimp [before]; omega
      have not_a : edgeColor E n c₂ e ≠ a := by
        have h := adjacent_colors_ne E n c₂ proper₂ before e prev
        rw [evens before prevEven] at h
        exact h.symm
      have possibilities := palette_exhaustive a b z (edgeColor E n c₂ e) palette (proper₂.1 _)
      rw [phase_preferred E n c₂ proper₂ _ _ _ _ _ _ _ _ hbzSwap e odd]
      rcases possibilities with h | h | h
      · exact (not_a h).elim
      · simp [h,hbz,he]
      · simp [h,he]
  have finalPorts (p : Fin n) : word c₃ (.inr p) = z := by
    let left : Fin (n+1) := p.castSucc
    let right : Fin (n+1) := p.succ
    have hleft := proper₃.2 (.inr (.inr p)) (pathDart n left true)
      (by simp [Attached,series,seriesVert,strip,pathDart,left]; rfl) (by simp [pathDart])
    have hright := proper₃.2 (.inr (.inr p)) (pathDart n right false)
      (by simp [Attached,series,seriesVert,strip,pathDart,right]; rfl) (by simp [pathDart])
    rw [pathDart_color,finalEdges] at hleft hright
    have possibilities := palette_exhaustive a b z (word c₃ (.inr p)) palette (proper₃.1 _)
    have parity : (left.val % 2 = 0) ↔ ¬right.val % 2 = 0 := by dsimp [left,right]; omega
    rcases possibilities with h | h | h
    · by_cases he : left.val % 2 = 0
      · exact (hleft (by simpa [he,word] using h)).elim
      · have hr : right.val % 2 = 0 := by omega
        exact (hright (by simpa [hr,word] using h)).elim
    · by_cases he : left.val % 2 = 0
      · have hr := parity.1 he
        exact (hright (by simpa [hr,word] using h)).elim
      · exact (hleft (by simpa [he,word] using h)).elim
    · exact h
  refine ⟨c₃,a,b,z,palette,history₁.trans _ (history₂.trans _ history₃),proper₃,?_,finalEdges,finalPorts⟩
  calc
    restrict₁ E (strip n) c₃ = restrict₁ E (strip n) c₂ := phase_retains_exterior E n c₂ proper₂ _ _ _ _ _ _ _ _
    _ = restrict₁ E (strip n) c₁ := phase_retains_exterior E n c₁ proper₁ _ _ _ _ _ _ _ _
    _ = restrict₁ E (strip n) c := phase_retains_exterior E n c proper _ _ _ _ _ _ _ _

section FiniteExterior
variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Four-port cubic cut parity supplies the equal-end hypothesis; it is not
an extra favourable colouring choice. -/
theorem equal_end_colors (hcubic : GoertzelV24PortTangleCutParity.IsCubic E)
    (c : Coloring (Attached E n)) (proper : IsProper c) :
    edgeColor E n c (Fin.last n) = edgeColor E n c 0 := by
  let q := fun p : Fin 4 => word (restrict₂ E (strip n) c) (.inl p)
  have hp := isProper_restrict₂ E (strip n) proper
  have left : ProperColorTriple (q 0) (q 1) (edgeColor E n c 0) := by
    refine ⟨hp.1 _,hp.1 _,proper.1 _,?_,?_,?_⟩
    · exact hp.2 (.inr (.inl 0)) (.inr (.inl 1)) rfl (by simp)
    · exact hp.2 (.inr (.inl 0)) (.inl (0,false)) rfl (by simp)
    · exact hp.2 (.inr (.inl 1)) (.inl (0,false)) rfl (by simp)
  have right : ProperColorTriple (q 2) (q 3) (edgeColor E n c (Fin.last n)) := by
    refine ⟨hp.1 _,hp.1 _,?_,?_,?_,?_⟩
    · rw [←pathDart_color E n c (Fin.last n) true]; exact proper.1 _
    · exact hp.2 (.inr (.inl 2)) (.inr (.inl 3)) rfl (by simp)
    · have h := hp.2 (.inr (.inl 2)) (.inl (Fin.last n,true)) rfl (by simp)
      change q 2 ≠ c.color (pathDart n (Fin.last n) true) at h
      simpa only [pathDart_color] using h
    · have h := hp.2 (.inr (.inl 3)) (.inl (Fin.last n,true)) rfl (by simp)
      change q 3 ≠ c.color (pathDart n (Fin.last n) true) at h
      simpa only [pathDart_color] using h
  have cut := GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero E hcubic
    (restrict₁ E (strip n) c) (isProper_restrict₁ E (strip n) proper)
  have seam : ∀ p : Fin 4, word (restrict₁ E (strip n) c) (.inr p) = q p := by
    intro p; simp only [q,word_restrict₁,word_restrict₂]
  have sum : (q 0 + q 1) + (q 2 + q 3) = 0 := by
    simp only [Fintype.sum_sum_type,Fintype.sum_empty,zero_add,
      Fin.sum_univ_succ,seam,add_zero] at cut
    change q 0 + (q 1 + (q 2 + q 3)) = 0 at cut
    simpa only [add_assoc] using cut
  have eq : q 0 + q 1 = q 2 + q 3 := by
    calc
      q 0 + q 1 = (q 0 + q 1) + ((q 2 + q 3) + (q 2 + q 3)) := by simp
      _ = ((q 0 + q 1) + (q 2 + q 3)) + (q 2 + q 3) := by abel
      _ = q 2 + q 3 := by rw [sum,zero_add]
  rw [FullereneL0ColourContract.triple_third right,
      FullereneL0ColourContract.triple_third left,eq]

theorem normalize_cubic (hcubic : GoertzelV24PortTangleCutParity.IsCubic E)
    (c : Coloring (Attached E n)) (proper : IsProper c) (even : n % 2 = 0) :
    ∃ last : Coloring (Attached E n), ∃ a b z : Color,
      ProperColorTriple a b z ∧ History (Attached E n) c last ∧ IsProper last ∧
      restrict₁ E (strip n) last = restrict₁ E (strip n) c ∧
      (∀ e, edgeColor E n last e = if e.val % 2 = 0 then a else b) ∧
      (∀ p : Fin n, word last (.inr p) = z) :=
  normalize E n c proper even (equal_end_colors E n hcubic c proper)

end FiniteExterior

/-- Alternating rim edges and the third colour on the shared chord. -/
def rimEdges (a b z : Color) (e : Fin 9) : Color :=
  if e.val = 8 then z else if e.val % 2 = 0 then a else b

def rimColouring (a b z : Color) : Coloring FullereneL0ColourContract.expanded :=
  FullereneL0ColourContract.newField (fun _ => z) (rimEdges a b z)

theorem rimColouring_proper (a b z : Color) (palette : ProperColorTriple a b z) :
    IsProper (rimColouring a b z) := by
  rw [rimColouring,FullereneL0ColourContract.new_proper_iff]
  simp only [FullereneL0ColourContract.NewExtension,rimEdges]
  norm_num
  unfold ProperColorTriple at palette ⊢
  rcases palette with ⟨ha,hb,hz,hab,haz,hbz⟩
  tauto

def closingPorts : (Fin 6 ⊕ Empty) ≃ Fin 6 where
  toFun := Sum.elim id Empty.elim
  invFun := Sum.inl
  left_inv := by rintro (p | e); rfl; exact e.elim
  right_inv := fun _ => rfl

def closingRim : PortTangle (Fin 8) FullereneL0ColourContract.NewI (Fin 6 ⊕ Empty) :=
  PortTangleKempeRestriction.reindexed FullereneL0ColourContract.expanded closingPorts

def closingRimColouring (a b z : Color) : Coloring closingRim where
  color := (rimColouring a b z).color ∘ Sum.map id closingPorts
  invariant := (rimColouring a b z).invariant

theorem closingRimColouring_proper (a b z : Color) (palette : ProperColorTriple a b z) :
    IsProper (closingRimColouring a b z) := by
  have hp := rimColouring_proper a b z palette
  refine ⟨fun _ => hp.1 _,?_⟩
  intro d e hv hne
  apply hp.2 _ _ hv
  intro heq
  apply hne
  rcases d with d | (p | x) <;> rcases e with e | (q | y)
  all_goals first | exact x.elim | exact y.elim | simp_all

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- An actual L0 reconstruction for every six-port even-strip exterior.
The witness is a physical history, a literal proper rim colouring and their
proper serial gluing, with the full original four-port exterior unchanged. -/
theorem l0_reconstruction (hcubic : GoertzelV24PortTangleCutParity.IsCubic E)
    (c : Coloring (Attached E 6)) (proper : IsProper c) :
    ∃ last : Coloring (Attached E 6), ∃ a b z : Color,
      History (Attached E 6) c last ∧ IsProper last ∧
      restrict₁ E (strip 6) last = restrict₁ E (strip 6) c ∧
      IsProper (closingRimColouring a b z) ∧
      (∀ p : Fin 6, word last (.inr p) = word (closingRimColouring a b z) (.inl p)) ∧
      IsProper (glueColoring (Attached E 6) closingRim last (closingRimColouring a b z)) := by
  obtain ⟨last,a,b,z,palette,history,hlast,retained,_,ports⟩ :=
    normalize_cubic E 6 hcubic c proper (by decide +kernel)
  have hrim := closingRimColouring_proper a b z palette
  have common : ∀ p : Fin 6, word last (.inr p) = word (closingRimColouring a b z) (.inl p) := ports
  refine ⟨last,a,b,z,history,hlast,retained,hrim,common,?_⟩
  apply isProper_of_restricts
  · rw [restrict₁_glueColoring]; exact hlast
  · rw [restrict₂_glueColoring _ _ _ _ common]; exact hrim

def closingOld : PortTangle (Fin 4) FullereneL0ColourContract.OldI (Fin 6 ⊕ Empty) :=
  PortTangleKempeRestriction.reindexed FullereneL0ColourContract.old closingPorts

/-- Start with a proper smaller closed map, remove its old patch, execute the
physical exterior history and glue the larger patch through the final common
word. Intermediate exterior fields need not extend through the old patch. -/
theorem l0_from_smaller (hcubic : GoertzelV24PortTangleCutParity.IsCubic E)
    (smaller : Coloring (series (Attached E 6) closingOld)) (proper : IsProper smaller) :
    ∃ last : Coloring (Attached E 6), ∃ a b z : Color,
      History (Attached E 6) (restrict₁ (Attached E 6) closingOld smaller) last ∧
      restrict₁ E (strip 6) last =
        restrict₁ E (strip 6) (restrict₁ (Attached E 6) closingOld smaller) ∧
      IsProper (glueColoring (Attached E 6) closingRim last (closingRimColouring a b z)) := by
  obtain ⟨last,a,b,z,history,_,retained,_,_,rebuilt⟩ :=
    l0_reconstruction E hcubic (restrict₁ (Attached E 6) closingOld smaller)
      (isProper_restrict₁ (Attached E 6) closingOld proper)
  exact ⟨last,a,b,z,history,retained,rebuilt⟩

end Mettapedia.GraphTheory.FourColor.EvenPortStripKempeNormalization
