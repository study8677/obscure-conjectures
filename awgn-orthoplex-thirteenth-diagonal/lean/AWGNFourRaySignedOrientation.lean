import AWGNFourRayCanonicalFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale)
open PlanarAux (Point score perp)

noncomputable def orientationSign (z : R) : R := by
  classical
  exact if 0<z then 1 else -1

theorem orientation_sign_square (z : R) : orientationSign z*orientationSign z=1 := by
  classical
  by_cases P : 0<z <;> simp only [orientationSign,P,ite_true,ite_false] <;> grind

theorem orientation_sign_positive (z : R) (h : z≠0) : 0<orientationSign z*z := by
  classical
  by_cases P : 0<z <;> simp only [orientationSign,P,ite_true,ite_false] <;> grind

def signedPerpPoint (ρ : R) (a : Point) : Point := ⟨ρ*(-a.y),ρ*a.x⟩

theorem signed_perp_score (ρ : R) (a b : Point) : score (signedPerpPoint ρ a) b=ρ*perp a b := by
  unfold signedPerpPoint score perp
  grind

theorem signed_perp_fixed_tail (ρ : R) (a : Point) (j : Fin (5+2)) :
    ρ*fixedTailVector ⟨-a.y,a.x⟩ j=fixedTailVector (signedPerpPoint ρ a) j := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simp [fixedTailVector,AwgnFieldToolkit.mul_zero]
  · unfold fixedTailVector
    rw [Fin.addCases_right,Fin.addCases_right]
    have E : i=0 ∨ i=1 := by omega
    rcases E with E|E <;> subst i <;> rfl

theorem grouped_cross_signed_orthogonality {m a b : Nat} (V : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead V)) (hi : AwgnFieldProjection.CoordinateIndependent V)
    (P : Fin a→Fin (m+2)→R) (Q : Fin b→Fin (m+2)→R)
    (α : Fin a→R) (β : Fin b→R) (p q ρ : R) (hn : p≠0 ∨ q≠0) (hs : ρ*ρ=1) :
    let X := normalGraphX V h
    let Y := normalGraphY V h
    let E := normalRotateE X Y p q
    let F := fun j=>ρ*normalRotateF X Y p q j
    let RA := orthogonalResidual V hi (coordinates P α)
    let RB := orthogonalResidual V hi (coordinates Q β)
    (finSum (fun i=>α i*dot E (orthogonalResidual V hi (P i)))=0)→
    (finSum (fun j=>β j*dot F (orthogonalResidual V hi (Q j)))=0)→
    (∃ c:R,RA=(fun j=>c*F j)) ∧ (∃ c:R,RB=(fun j=>c*E j)) ∧ dot RA RB=0 := by
  intro X Y E F RA RB hE hF
  let G := normalRotateF X Y p q
  have Ac : finSum (fun i=>α i*dot (orthogonalResidual V hi (P i)) E)=0 := by
    simpa only [AwgnFieldProjection.dot_comm E] using hE
  have Bc : finSum (fun j=>β j*dot (orthogonalResidual V hi (Q j)) G)=0 := by
    have Pp : (fun j=>β j*dot F (orthogonalResidual V hi (Q j)))=
        (fun j=>ρ*(β j*dot (orthogonalResidual V hi (Q j)) G)) := by
      funext j
      change β j*dot (fun k=>ρ*G k) _=_
      rw [dot_scale_left_real,AwgnFieldProjection.dot_comm G]
      grind
    rw [Pp,finSum_scale] at hF
    have n : ρ≠0 := by grind
    grind
  obtain ⟨aLine,bLine,cross⟩ := grouped_cross_orthogonality V h hi P Q α β p q hn Ac Bc
  refine ⟨?_,bLine,cross⟩
  obtain ⟨c,H⟩ := aLine
  refine ⟨c*ρ,?_⟩
  funext j
  have h := congrFun H j
  change RA j=(c*ρ)*(ρ*G j)
  change RA j=c*G j at h
  grind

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
