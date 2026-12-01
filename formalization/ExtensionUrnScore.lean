import ExtensionFisherScore
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! E06-8. The pure-birth experiment starts from x marked cells among n.
A recorded word consists of the next L parent colours. Expectations below sum
over every word, with its actual neutral Pólya path probability. -/
namespace Research.UrnInformation

open Finset
noncomputable section

def step (n x s : ℝ) (mark : Bool) : ℝ :=
  if mark then (1+s)*x/(n+s*x) else (n-x)/(n+s*x)

def mass (n x s : ℝ) : List Bool → ℝ
  | [] => 1
  | i :: w => step n x s i * mass (n+1) (if i then x+1 else x) s w

def score (n x : ℝ) : List Bool → ℝ
  | [] => 0
  | i :: w => (if i then 1 else 0) - x/n +
      score (n+1) (if i then x+1 else x) w

private theorem step_pos {n x : ℝ} (hx : 0 < x) (hn : x < n) (i : Bool) :
    0 < step n x 0 i := by
  have hnpos := hx.trans hn
  have hdiff := sub_pos.mpr hn
  cases i <;> simpa [step] using div_pos (by first | exact hdiff | exact hx) hnpos

private theorem dstep {n x : ℝ} (hx : 0 < x) (hn : x < n) (i : Bool) :
    HasDerivAt (fun s => step n x s i)
      (step n x 0 i * ((if i then 1 else 0)-x/n)) 0 := by
  have hn0 : n ≠ 0 := (hx.trans hn).ne'
  have den := ((hasDerivAt_const (0 : ℝ) n).add ((hasDerivAt_id (0 : ℝ)).mul_const x))
  have nz : n+0*x ≠ 0 := by simpa
  cases i
  · convert (hasDerivAt_const (0 : ℝ) (n-x)).div den nz using 1
    simp [step, id_eq]
    field_simp [hn0]
    ring_nf
    simp
  · convert (((hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id (0 : ℝ))).mul_const x).div den nz using 1
    simp [step, id_eq]
    field_simp [hn0]
    ring_nf

theorem word_likelihood {n x : ℝ} (hx : 0<x) (hn : x<n) (w : List Bool) :
    0 < mass n x 0 w ∧ HasDerivAt (fun s => mass n x s w) (mass n x 0 w * score n x w) 0 := by
  induction w generalizing n x with
  | nil => simpa [mass,score] using And.intro (zero_lt_one : (0 : ℝ) < 1) (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | cons i w ih =>
    have hpos : 0 < (if i then x+1 else x) := by cases i <;> simp <;> linarith
    have hlt : (if i then x+1 else x) < n+1 := by cases i <;> simp <;> linarith
    obtain ⟨p,d⟩ := ih hpos hlt
    refine ⟨mul_pos (step_pos hx hn _) p, ?_⟩
    convert (dstep hx hn i).mul d using 1
    simp only [mass,score]
    ring

theorem log_score {n x : ℝ} (hx : 0<x) (hn : x<n) (w : List Bool) :
    deriv (fun s => Real.log (mass n x s w)) 0 = score n x w := by
  obtain ⟨p,d⟩ := word_likelihood hx hn w
  rw [(d.log p.ne').deriv]
  field_simp

/-- Exact summation over the two possible colours at each birth. -/
def expect (n x : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | L+1, f => step n x 0 false * expect (n+1) x L (fun w => f (false::w)) +
      step n x 0 true * expect (n+1) (x+1) L (fun w => f (true::w))

private theorem step_total {n x : ℝ} (hn : n ≠ 0) :
    step n x 0 false + step n x 0 true = 1 := by simp [step]; field_simp [hn]

private theorem expand {n x : ℝ} (hx : 0<x) (hn : x<n) (L : ℕ)
    (f : List Bool → ℝ) (a b c : ℝ) :
    expect n x L (fun w => a + b*f w + c*(f w)^2) =
      a+b*expect n x L f +c*expect n x L (fun w => (f w)^2) := by
  induction L generalizing n x f with
  | zero => rfl
  | succ L ih =>
    simp only [expect]
    rw [ih hx (by linarith), ih (by linarith : 0<x+1) (by linarith)]
    linear_combination a * step_total (x:=x) (hx.trans hn).ne'

def harmonic (n : ℝ) : ℕ → ℝ
  | 0 => 0
  | L+1 => 1/n + harmonic (n+1) L

/-- Fisher information for the full parent colour history. Both the zero mean
and the second moment refer to derivatives of the genuine word density. -/
theorem history_information {n x : ℝ} (hx : 0<x) (hn : x<n) (L : ℕ) :
    expect n x L (score n x) = 0 ∧
    expect n x L (fun w => (score n x w)^2) =
      x*(n-x)/(n*(n+1)) * (L + harmonic n L) := by
  induction L generalizing n x with
  | zero => simp [expect, score, harmonic]
  | succ L ih =>
    have hn0 := (hx.trans hn).ne'
    have h1 : n+1 ≠ 0 := by linarith
    have h2 : n+1+1 ≠ 0 := by linarith
    obtain ⟨m0,v0⟩ := ih hx (by linarith : x<n+1)
    obtain ⟨m1,v1⟩ := ih (by linarith : 0<x+1) (by linarith : x+1<n+1)
    have first {r y : ℝ} (hy : 0<y) (hr : y<r) (z : ℝ) :
        expect r y L (fun w => z+score r y w) = z+expect r y L (score r y) := by
      simpa using expand hy hr L (score r y) z 1 0
    have second {r y : ℝ} (hy : 0<y) (hr : y<r) (z : ℝ) :
        expect r y L (fun w => (z+score r y w)^2) =
          z^2+2*z*expect r y L (score r y)+expect r y L (fun w => (score r y w)^2) := by
      have he : (fun w => (z+score r y w)^2) =
          fun w => z^2+2*z*score r y w+1*(score r y w)^2 := by funext w; ring
      rw [he]
      simpa using expand hy hr L (score r y) (z^2) (2*z) 1
    simp only [expect, score, Bool.false_eq_true, ↓reduceIte, harmonic, Nat.cast_succ]
    constructor
    · rw [first hx (by linarith), first (by linarith : 0<x+1) (by linarith), m0, m1]
      simp [step]; field_simp; ring
    · rw [second hx (by linarith), second (by linarith : 0<x+1) (by linarith), m0, m1, v0, v1]
      simp [step]; field_simp; ring

/-- A single terminal cell is sampled uniformly after the L births.
The recursion integrates the terminal sample against the selected path law. -/
def readProb (n x : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => x/n
  | L+1, s => step n x s false * readProb (n+1) x L s +
      step n x s true * readProb (n+1) (x+1) L s

theorem one_read_law {n x : ℝ} (hx : 0<x) (hn : x<n) (L : ℕ) :
    readProb n x L 0 = x/n ∧ HasDerivAt (readProb n x L)
      (x*(n-x)/(n*(n+1)) * harmonic n L) 0 := by
  induction L generalizing n x with
  | zero => exact ⟨rfl, by simpa [readProb,harmonic] using hasDerivAt_const (0 : ℝ) (x/n)⟩
  | succ L ih =>
    have h0 := (hx.trans hn).ne'
    have h1 : n+1 ≠ 0 := by linarith
    have h2 : n+1+1 ≠ 0 := by linarith
    obtain ⟨p0,d0⟩ := ih hx (by linarith : x<n+1)
    obtain ⟨p1,d1⟩ := ih (by linarith : 0<x+1) (by linarith : x+1<n+1)
    constructor
    · rw [readProb,p0,p1]
      simp [step]
      field_simp
      ring
    · have d := ((dstep hx hn false).mul d0).add ((dstep hx hn true).mul d1)
      convert d using 1
      rw [p0,p1]
      simp [step,harmonic]
      field_simp
      ring

def readMass (n x : ℝ) (L : ℕ) (v : Bool) (s : ℝ) :=
  if v then readProb n x L s else 1-readProb n x L s

/-- Exact Fisher information for one uniformly sampled terminal cell. -/
theorem one_read_information {n x : ℝ} (hx : 0<x) (hn : x<n) (L : ℕ) :
    (∑ v : Bool, readMass n x L v 0 * (deriv (fun s => Real.log (readMass n x L v s)) 0)^2) =
      x*(n-x)/(n+1)^2 * (harmonic n L)^2 := by
  obtain ⟨p,d⟩ := one_read_law hx hn L
  have h0 := (hx.trans hn).ne'
  have h1 : n+1 ≠ 0 := by linarith
  have hx0 := hx.ne'
  have he : 1-x/n ≠ 0 := by
    have : x/n < 1 := (div_lt_one (hx.trans hn)).mpr hn
    linarith
  have dp := d.log (by rw [p]; exact div_ne_zero hx0 h0)
  have dm := ((hasDerivAt_const (0 : ℝ) 1).sub d).log (by rw [p]; exact he)
  simp only [Fintype.sum_bool, readMass, ↓reduceIte, Bool.false_eq_true]
  rw [dp.deriv, dm.deriv, p]
  field_simp [h0,h1,hx0,he,sub_ne_zero.mpr hn.ne.symm]
  ring

end
end Research.UrnInformation
