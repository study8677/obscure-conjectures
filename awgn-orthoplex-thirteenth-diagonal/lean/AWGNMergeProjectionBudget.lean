import AWGNSharpMergedExterior
import AWGNDualThreeBlockRawLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt div_mul_cancel)

theorem physical_weighted_correction_in_budget (s U M w a : R)
    (s0 : 0≤s) (up : 0<U)
    (absBound : realAbs w≤M/U) (room : s*M≤a*(U*U)) :
    s*realAbs w≤a*U := by
  have E := div_mul_cancel (a:=M) (show U≠0 by grind only)
  have F := mul_le_mul_of_nonneg_left absBound s0
  have H : (s*realAbs w)*U≤(a*U)*U := by
    calc
      _≤(s*(M/U))*U := mul_le_mul_of_nonneg_right F (le_of_lt up)
      _=s*M := by grind only
      _≤a*(U*U) := room
      _=_ := by grind only
  apply positive_scale_le_cancel up
  grind only

theorem extra_merge_projection_rate_envelope {m : Nat}
    (s lam mu D : Nat→R) (α : Nat→Fin m→R) (k : R)
    (s0 : ∀ t,0≤s t) (D0 : ∀ t,0≤D t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (ap : ∀ t i,0<α t i) (k0 : 0≤k)
    (L : ∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) :
    ∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i x,realAbs x≤2*k*((mu t*s t*D t)/α t i)→s t*realAbs x≤e t*(lam t*α t i) := by
  obtain ⟨e,e0,eL,room⟩ := dual_cross_rate_envelope s lam mu D α k 1 s0 D0 lp mp ap k0 (by grind only) L
  refine ⟨e,e0,eL,fun t i x hx=>?_⟩
  have J := div_mul_cancel (a:=mu t*s t*D t) (show α t i≠0 by have H:=ap t i;grind only)
  have H := div_mul_cancel (a:=2*k*(mu t*s t*D t)) (show α t i≠0 by have H:=ap t i;grind only)
  have E : 2*k*((mu t*s t*D t)/α t i)=(2*k*(mu t*s t*D t))/α t i := by grind only
  rw [E] at hx
  have Q := room t i
  have Hh := physical_weighted_correction_in_budget (s t) (α t i) _ x (e t*lam t) (s0 t) (ap t i) hx (by grind only)
  grind only

set_option maxHeartbeats 2400000 in
theorem combined_merged_projection_budget {a b p q d : Nat}
    (W : Fin (a+b)→Fin d→R) (hi : CoordinateIndependent W)
    (ha : CoordinateIndependent (fun i : Fin a=>W (Fin.castAdd b i)))
    (hb : CoordinateIndependent (fun i : Fin b=>W (Fin.natAdd a i)))
    (A : Fin p→Fin d→R) (B : Fin q→Fin d→R)
    (oa : Fin a→Fin p) (ob : Fin b→Fin q)
    (θ α : Fin p→R) (γ β : Fin q→R) (s l m eA eB fA fB : R)
    (s0 : 0≤s) (eA0 : 0≤eA) (eB0 : 0≤eB) (fA0 : 0≤fA) (fB0 : 0≤fB)
    (posθ : ∀ i,0≤θ i) (posγ : ∀ j,0≤γ j)
    (domA : ∀ i,l*α i≤2*θ i) (domB : ∀ j,m*β j≤2*γ j)
    (sum : finSum θ+finSum γ=1) :
    let U := coordinates A θ
    let V := coordinates B γ
    let WA := fun i : Fin a=>W (Fin.castAdd b i)
    let WB := fun i : Fin b=>W (Fin.natAdd a i)
    let Pre := fun j=>orthogonalResidual WA ha U j+orthogonalResidual WB hb V j
    let e := projectionCoefficients W hi Pre
    (∀ i,s*realAbs (projectionCoefficients WA ha U i)≤eA*(l*α (oa i))) →
    (∀ j,s*realAbs (projectionCoefficients WB hb V j)≤eB*(m*β (ob j))) →
    (∀ i,s*realAbs (e (Fin.castAdd b i))≤fA*(l*α (oa i))) →
    (∀ j,s*realAbs (e (Fin.natAdd a j))≤fB*(m*β (ob j))) →
    let X : Fin (p+q)→Fin d→R := Fin.addCases A B
    let w : Fin (p+q)→R := Fin.addCases θ γ
    let ρ : Fin (a+b)→Fin (p+q) := Fin.addCases (fun i=>Fin.castAdd q (oa i)) (fun j=>Fin.natAdd p (ob j))
    let c0 : Fin (a+b)→R := Fin.addCases (projectionCoefficients WA ha U) (projectionCoefficients WB hb V)
    let c := fun i=>c0 i+e i
    (∀ i,0≤w i) ∧ finSum w=1 ∧
    (orthogonalResidual W hi Pre=(fun j=>coordinates X w j-coordinates W c j)) ∧
    (∀ i,s*realAbs (c i)≤2*(eA+eB+fA+fB)*w (ρ i)) := by
  intro U V WA WB Pre e ownA ownB exA exB X w ρ c0 c
  have WW : coordinates X w=(fun j=>U j+V j) := by
    have H := coordinates_of_two_row_parts X θ γ
    simpa only [X,Fin.addCases_left,Fin.addCases_right] using H
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact Fin.addCases (motive:=fun i=>0≤w i)
      (fun i=>by simpa only [w,Fin.addCases_left] using posθ i)
      (fun j=>by simpa only [w,Fin.addCases_right] using posγ j) i
  · rw [AwgnFieldProjection.finSum_partition]
    simpa only [w,Fin.addCases_left,Fin.addCases_right] using sum
  · rw [WW]
    exact (two_own_projection_representation W hi ha hb U V).1
  · intro i
    refine Fin.addCases (motive:=fun i=>s*realAbs (c i)≤2*(eA+eB+fA+fB)*w (ρ i)) (fun i=>?_) (fun j=>?_) i
    · simp only [c,c0,ρ,w,Fin.addCases_left]
      change s*realAbs (projectionCoefficients WA ha U i+e (Fin.castAdd b i))≤2*(eA+eB+fA+fB)*θ (oa i)
      apply scaled_abs_add_owner_bound s _ _ _ _ _ s0 (ownA i) (exA i)
      have J := mul_le_mul_of_nonneg_left (domA (oa i)) (show 0≤eA+fA by grind only)
      have H := mul_le_mul_of_nonneg_right (show eA+fA≤eA+eB+fA+fB by grind only) (posθ (oa i))
      grind only
    · simp only [c,c0,ρ,w,Fin.addCases_right]
      change s*realAbs (projectionCoefficients WB hb V j+e (Fin.natAdd a j))≤2*(eA+eB+fA+fB)*γ (ob j)
      apply scaled_abs_add_owner_bound s _ _ _ _ _ s0 (ownB j) (exB j)
      have J := mul_le_mul_of_nonneg_left (domB (ob j)) (show 0≤eB+fB by grind only)
      have H := mul_le_mul_of_nonneg_right (show eB+fB≤eA+eB+fA+fB by grind only) (posγ (ob j))
      grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
