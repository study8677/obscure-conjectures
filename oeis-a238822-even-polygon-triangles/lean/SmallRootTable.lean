import Lean
import FixedRootTables

/-! Exact finite arithmetic models of the two residual root orders for A238822. -/
namespace A238822Even.SmallRootTable

open Lean.Grind
open A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum
open MonicRemainder FixedRootTables
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

def phi6 : List Int := [1,-1]

theorem phi6_zero (x : A) (hx : IsExactRoot x 6)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) : evalInt x phi6+x^2=0 := by
  have hneg : x^3=(-1:A) := half_root_neg x 3 (by decide) hx dom
  have hm : (x+1)*(evalInt x phi6+x^2)=0 := by
    have he : evalInt x phi6=1-x := by
      simp only [phi6,evalInt_cons,Ring.intCast_neg,Ring.intCast_one,
        show evalInt x []=0 from rfl,Semiring.mul_zero,Semiring.add_zero]
      grind
    rw [he]
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at hneg ⊢
    grind
  apply (dom _ _ hm).resolve_left
  intro h
  have he : x=(-1:A) := by grind
  have h2 : x^2=1 := by rw [he,Semiring.pow_succ,Semiring.pow_one]; grind
  exact hx.2 2 (by decide) (by decide) h2

def theta (d : Nat) : List Int := if d=1 then phi6 else phi30
def packed (d j : Nat) : Int := PentagonRadix.encode 128 (powers (theta d) j)

theorem theta_zero (d : Nat) (h : d=1∨d=5) (x : A) (hx : IsExactRoot x (6*d))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    evalInt x (theta d)+x^(theta d).length=0 := by
  rcases h with rfl|rfl
  · exact phi6_zero x hx dom
  · exact phi30_zero x hx dom

def rowsBounded (d : Nat) : Bool :=
  (List.range (6*d)).all (fun j => (powers (theta d) j).all
    (fun c => decide ((-6:Int)≤c ∧ c≤6)))

private theorem table_facts (d : Nat) (h : d=1∨d=5) :
    1<6*d ∧ 0<(theta d).length ∧ (theta d).length=(unitIndices (6*d)).length ∧
    rowsBounded d=true := by
  rcases h with rfl|rfl <;> decide

theorem root_sum_iff_packed (d : Nat) (h : d=1∨d=5) (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (len : terms.length≤6) (ub : ∀ j∈terms, j<6*d) :
    (terms.map (packed d)).sum=0 ↔ sumR terms (fun j => x^j)=0 := by
  let phi := theta d
  let rows := terms.map (powers phi)
  obtain ⟨hN,hPhi,hOrd,hBd⟩ := table_facts d h
  have hRows : rows.length≤6 := by simpa [rows] using len
  have hLen (row : List Int) (hr : row∈rows) : row.length=phi.length := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    exact powers_length _ hPhi e
  have hB (row : List Int) (hr : row∈rows) : PentagonRadix.Bounded 6 row := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    unfold rowsBounded at hBd
    rw [List.all_eq_true] at hBd
    have hE := hBd e (List.mem_range.mpr (ub e he))
    rw [List.all_eq_true] at hE
    intro t ht
    exact of_decide_eq_true (hE t ht)
  have hChar := sum_powers_zero_iff_vector x (6*d) hN hx hInt dom phi hPhi
    (Nat.le_of_eq hOrd) (theta_zero d h x hx dom) terms
  have hPack := PentagonRadix.encode_sum_zero_iff 128 6 phi.length rows
    (by decide) (by decide) (by omega) hLen hB
  simp only [rows,List.map_map,Function.comp_def] at hPack
  exact hPack.trans hChar.symm

end A238822Even.SmallRootTable

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
