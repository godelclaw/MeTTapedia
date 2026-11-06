import Mathlib.Tactic

/-!
# Exact packed colouring checks

Base-four digits are complete vertex colours. Base-16384 digits store
ordered edges with two seven-bit endpoints. Required colours use base
five, whose digit four means that the vertex has no boundary constraint.
The soundness lemmas expose every checked edge and boundary vertex.
-/
namespace FourColor.PackedColourChecker

def digit (base word index : ℕ) : ℕ := word / base^index % base
def colour (word vertex : ℕ) : ℕ := digit 4 word vertex
def endpoints (word index : ℕ) : ℕ × ℕ :=
  (word / 16384^index % 128, word / 16384^index / 128 % 128)

def proper (code : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, edges => (colour code (edges%128) != colour code (edges/128%128)) &&
      proper code n (edges/16384)

def agrees : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, code, required =>
      (required%5 == 4 || code%4 == required%5) &&
      agrees n (code/4) (required/5)

theorem digit_tail (base word i : ℕ) :
    digit base (word/base) i = digit base word (i+1) := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_succ']

theorem endpoints_tail (word i : ℕ) :
    endpoints (word/16384) i = endpoints word (i+1) := by
  simp only [endpoints, Nat.div_div_eq_div_mul, pow_succ']

theorem proper_sound (code n edges : ℕ) (checked : proper code n edges = true)
    (i : ℕ) (hi : i < n) :
    colour code (endpoints edges i).1 ≠ colour code (endpoints edges i).2 := by
  induction n generalizing edges i with
  | zero => omega
  | succ n ih =>
    simp only [proper, Bool.and_eq_true, bne_iff_ne] at checked
    cases i with
    | zero => simpa [endpoints] using checked.1
    | succ i =>
      rw [← endpoints_tail]
      exact ih _ checked.2 i (by omega)

theorem agrees_sound (n code required : ℕ) (checked : agrees n code required = true)
    (i : ℕ) (hi : i < n) (specified : digit 5 required i ≠ 4) :
    colour code i = digit 5 required i := by
  induction n generalizing code required i with
  | zero => omega
  | succ n ih =>
    simp only [agrees, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at checked
    cases i with
    | zero =>
      simp only [digit, pow_zero, Nat.div_one] at specified
      rcases checked.1 with unconstrained | same
      · exact (specified unconstrained).elim
      · simpa [colour,digit] using same
    | succ i =>
      have tail := ih _ _ checked.2 i (by omega) (by simpa [digit_tail] using specified)
      simpa only [colour, digit_tail] using tail

end FourColor.PackedColourChecker
