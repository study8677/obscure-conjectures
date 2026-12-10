import AWGNInactiveRegularMovingHeadRoute

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3100000 in
theorem physical_last_regular_compact_route {m n h a k d : Nat}
    (dim : d=h+1)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Head : Fin h→Fin d→R) (HI : CoordinateIndependent Head)
    (HT : Nat→Fin h→Fin d→R) (HL : ∀ i j,RealConverges (fun t=>HT t i j) (Head i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin 1→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ab : ∀ i j,A i≠B j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (s eps w : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (wp : ∀ t,0<w t)
    (θ : Nat→Fin a→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (v : Fin 1→Fin d→R) (VI : CoordinateIndependent v)
    (vn : ∀ i j,dot (Head i) (v j)=0) (vv : ∀ i j,i≠j→dot (v i) (v j)≤0)
    (f : Fin (k+1)→Fin d→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (Head i) (f j)=0)
    (C : R) (C0 : 0≤C) (covers : ∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→centroidRawProfile (Z t (o i))≤C) :
    let hw := fr.2.2.2.2.2.2.2.1
    let oa := fun i=>virtualOwnerTag A (o i)
    let ob := fun i=>virtualOwnerTag B (o i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    let U := fun t=>coordinates (fun j=>Z t (A j)) (θ t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ t i,dot (HT t i) (P t)=0) →
    (∀ j,RealConverges (fun t=>w t*P t j) 0) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (v i j)) →
    (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (U (σ t)) (fun i=>Z (σ t) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin d→R,∃ c : Fin 1→R,
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ (∀ i,0<c i) ∧ 0<dot y y ∧
        y=(fun j=> -(coordinates v c j)) ∧
        (∀ i,0<c i→∀ j,dot (v i) (f j)=0) ∧
        (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>w (σ t)/q t) 0 ∧
        ∀ i,RealConverges (fun t=>q t*z (σ t) i*(K-dot (U (σ t)) (Z (σ t) (B i)))) (-(dot y (v i)))) := by
  intro hw oa ob z U P x norm small zL vL pL hA hF
  obtain ⟨σ,ss,bounded|⟨q,y,c,qp,qL,c0,yp,anti,_,recv,yL,rat,raw⟩⟩ :=
    physical_inactive_regular_moving_head_compact_route dim W W0 WL Head HI HT HL Z o good A B F ag bg fg
      ab fa fb s eps w K H Q S G fr sp sL ep eL wp θ θ0 θ1 v VI vn vv f fl fn C C0 covers norm small zL vL pL hA hF
  · exact ⟨σ,ss,Or.inl bounded⟩
  · have cp i : 0<c i := by
      by_cases H : c i=0
      · have E : c=(fun _=>0) := by
          funext j
          have e : j=i := Subsingleton.elim j i
          rwa [e]
        rw [E] at anti
        have O : coordinates v (fun _=>0)=(fun _=>0) := by
          funext j
          simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        rw [O] at anti
        have Y : y=(fun _=>0) := by rw [anti];funext j;grind only
        rw [Y,AwgnFieldProjection.dot_zero_right] at yp
        grind only
      · have H0 := c0 i
        grind only
    exact ⟨σ,ss,Or.inr ⟨q,y,c,qp,qL,cp,yp,anti,recv,yL,rat,raw⟩⟩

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
