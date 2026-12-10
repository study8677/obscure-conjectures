import AWGNFourInteriorUnionFrame
import AWGNFourInteriorDeficitRates
import AWGNThirdBoundaryDeficitRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
 
/-- Prepare the actual full union for the third correction. The old
three-block projection, including its slower divergent compact limit,
can be transferred without comparing individual centroid scales. -/
theorem third_boundary_enlarged_frame {m n r d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (old : Fin r→Fin n) (A B : Fin 2→CentroidBlock m)
    (ho : ∀ t,CoordinateIndependent (fun i=>W t (old i)))
    (own : ∀ i,(∃ j,o (old i)=A j) ∨ o (old i)=B 0)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (γ : Nat→Fin 3→R) (w : Nat→R)
    (vA vB : Fin 2→Fin d→R) (v : Fin d→R)
    (vn : ∀ i,dot (W0 i) v=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (pairExteriorSources (fun i=>Z t (A i)) (fun _ : Fin 1=>Z t (B 0))) (γ t)
    (∀ i j,RealConverges (fun t=>inv t (A i)*Z t (A i) j) (vA i j)) →
    (∀ i j,RealConverges (fun t=>inv t (B i)*Z t (B i) j) (vB i j)) →
    (∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (old i)) (ho t) (U t) j) (v j)) →
    ∃ l : Nat,∃ p : Fin l→Fin n,∃ ρ : Fin l→Fin 4,
      (∀ i,o (p i)=fourSource A B (ρ i)) ∧ (∀ i j,p i=p j→i=j) ∧
      (∀ i,(∃ j,o i=fourSource A B j)→∃ i',p i'=i) ∧
      (∀ i,∃ j,old i=p j) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
        let Y := fun t D=>orthogonalResidual (fun i=>W t (p i)) (h t) (Z t D)
        (∀ i j,RealConverges (fun t=>inv t (A i)*Y t (A i) j) (vA i j)) ∧
        (∀ i j,RealConverges (fun t=>inv t (B i)*Y t (B i) j) (vB i j)) ∧
        (∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (p i)) (h t) (U t) j) (v j)) := by
  intro inv U aL bL PL
  have wo i : ∃ j,o (old i)=fourSource A B j := by
    rcases own i with ⟨j,H⟩|H
    · exact ⟨Fin.castAdd 2 j,by rwa [fourSource_left]⟩
    · exact ⟨Fin.natAdd 2 (0:Fin 2),by rwa [fourSource_right]⟩
  have wi : ∀ t,CoordinateIndependent (W t) := frame.2.2.2.2.2.2.2.1
  obtain ⟨l,p,ρ,po,pi,co,mo,h⟩ := selected_union_owner_frame W wi o (fourSource A B) old wo
  obtain ⟨Pnew,HL⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame
    old p pi mo ho h U w v vn PL
  exact ⟨l,p,ρ,po,pi,co,mo,h,fun i=>HL (A i) (ag i) _ (aL i),fun i=>HL (B i) (bg i) _ (bL i),Pnew⟩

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
