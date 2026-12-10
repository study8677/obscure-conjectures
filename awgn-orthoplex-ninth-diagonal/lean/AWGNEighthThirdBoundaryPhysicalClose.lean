import AWGNEighthFourBalancedUnionLine
import AWGNThirdBoundaryScoreAndRates
import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum basisVec CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1700000 in
/-- Third balance and physical score transfer, once the two earlier
macros' verified rate packets and the common owner-frame geometry
are supplied on the same original subsequence. -/
theorem physical_third_boundary_line_scores {m n l k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (ainj : ∀ i j,fourSource A B i=fourSource A B j→i=j)
    (p : Fin l→Fin n) (ρ : Fin l→Fin 4) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=fourSource A B (ρ i)) (co : ∀ i,(∃ j,o i=fourSource A B j)→∃ l,p l=i)
    (h : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (Pold Re Rp Rq : Nat→Fin (n+4)→R)
    (θ α : Nat→Fin 2→R) (γ : Nat→Fin 3→R) (r w w2 a : Nat→R) (c cA c2 : R)
    (vA vB : Fin 2→Fin (n+4)→R)
    (wp : ∀ t,0<w t) (w2p : ∀ t,0<w2 t) (rp : ∀ t,0<r t)
    (thp : ∀ t i,0<θ t i) (ap : ∀ t i,0<α t i)
    (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (θb : ∀ t i,α t i/2≤θ t i)
    (γA : ∀ t i,γ t (Fin.castAdd 1 i)*(1+r t)=θ t i) (γB : ∀ t,γ t 2*(1+r t)=r t)
    (cp : 0<c) (cAp : 0<cA) (c2p : 0<c2) (vM : ∃ j,(-(c2*vB 1 j))≠0)
    (wi : CoordinateIndependent W0)
    (eh : ∀ i,dot (W0 i) (vA 0)=0)
    (ep : 0<dot (vA 0) (vA 0))
    (ph : ∀ i,dot (W0 i) (vB 0)=0) (qh : ∀ i,dot (W0 i) (vB 1)=0)
    (det : 0<dot (vB 0) (vB 0)*dot (vB 1) (vB 1)-dot (vB 0) (vB 1)*dot (vB 0) (vB 1))
    (aN : dot (vA 0) (vA 1)<0)
    (aOp : ∀ i,dot (vB 0) (vA i)=0) (aOq : ∀ i,dot (vB 1) (vA i)=0)
    (eL : ∀ j,RealConverges (fun t=>Re t j) (vA 0 j))
    (pL : ∀ j,RealConverges (fun t=>Rp t j) (vB 0 j))
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (vB 1 j))
    (w2L : RealConverges w2 0)
    (PoldL : ∀ j,RealConverges (fun t=>w2 t*Pold t j) (-(c2*vB 1 j)))
    (drop : ∀ j,RealConverges (fun t=>w t*(1+r t)*Pold t j) 0)
    (sA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (weight : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (value : CentroidBlock m→Fin (n+4)→R)
    (wt0 : ∀ t D,0≤weight t D)
    (wtL : ∀ D,good D→RealConverges (fun t=>weight t D) (ω D))
    (valL : ∀ D,good D→∀ j,RealConverges (fun t=>weight t D*Z t D j) (value D j))
    (mass : ∀ D,good D→ω D+coordSize (value D)=1)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i))
    (Fd : ∀ i j,F i≠fourSource A B j) (f : Fin k→Fin (n+4)→R)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0)
    (fe : ∀ i,dot (vA 0) (f i)=0)
    (fb : ∀ i j,dot (vB j) (f i)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let X3 := fun t=>pairExteriorSources (fun i=>Z t (A i)) (fun _ : Fin 1=>Z t (B 0))
    let Uold := fun t=>coordinates (X3 t) (γ t)
    let new := fun t D=>orthogonalResidual (fun i=>W t (p i)) (h t) (Z t D)
    (∀ i j,RealConverges (fun t=>inv t (A i)*new t (A i) j) (vA i j)) →
    (∀ i j,RealConverges (fun t=>inv t (B i)*new t (B i) j) (vB i j)) →
    RealConverges (fun t=>inv t (B 1)) 0 →
    (∀ j,RealConverges (fun t=>inv t (B 1)*Z t (B 1) j) (vB 1 j)) →
    (∀ j,RealConverges (fun t=>w2 t*orthogonalResidual (fun i=>W t (p i)) (h t) (Uold t) j) (-(c2*vB 1 j))) →
    RealConverges (fun t=>w t*r t/inv t (B 0)) c →
    (∀ i,∃ N,∀ t,N≤t→1≤w t*(dot (Re t) (new t (A 0))-dot (Re t) (new t (A 1)))*α t i) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (X3 t) K i j*γ t j/γ t i) 0) →
    (∀ t,realAbs (dot (Uold t) (Z t (B 1))-dot (Pold t) (Z t (B 1)))≤
      a t*(K-dot (Uold t) (Z t (B 1)))) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ g : Nat→Fin 4→R,
      (∀ t i,0≤g t i) ∧ (∀ t,finSum (g t)=1) ∧
      TargetMacroLimitEdges k
        (fun t=>coordinates (fun j=>Z (σ t) (fourSource A B j)) (g t)) (fun t i=>Z (σ t) (F i)) := by
  intro inv X3 Uold new anew bnew uDL DL PnewL rL buf oldL err
  have frameCopy := frame
  obtain ⟨shr,s0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap⟩ := frameCopy
  have ep0 : dot (vA 0) (vB 0)=0 := (AwgnFieldProjection.dot_comm _ _).trans (aOp 0)
  have eq0 : dot (vA 0) (vB 1)=0 := (AwgnFieldProjection.dot_comm _ _).trans (aOq 0)
  have sr D (dg : good D) : RealConverges (fun t=>s t/inv t D) 0 := by
    have E : (fun t=>s t/inv t D)=(fun t=>s t*centroidRawProfile (Z t D)) := by
      funext t
      have H : inv t D*centroidRawProfile (Z t D)=1 := compact_weight_profile_mass _ _
      have T : (s t/inv t D)*inv t D=s t := AwgnFieldToolkit.div_mul_cancel (by
        have P:=compact_weight_positive (fun _ : Fin 1=>Z t D) 0
        change 0<inv t D at P
        grind only)
      grind only
    rw [E]
    exact shr _ dg
  let X4 := fun t i=>Z t (fourSource A B i)
  let Y := fun t i=>new t (fourSource A B i)
  have good4 i : good (fourSource A B i) :=
    Fin.addCases (m:=2) (n:=2) (fun i=>by simpa only [fourSource_left] using ag i)
      (fun i=>by simpa only [fourSource_right] using bg i) i
  have A4 t : boundarySources (X3 t) (Z t (B 1))=X4 t := by
    funext i
    refine Fin.addCases (m:=3) (n:=1) (fun i=>?_) (fun i=>?_) i
    · rw [boundarySources_old]
      refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun j=>?_) i
      · simp only [X3,X4,pairExteriorSources_left]
        change _=Z t (fourSource A B (Fin.castAdd 2 j))
        rw [fourSource_left]
      · simp only [X3,X4,pairExteriorSources_right]
        have E : Fin.castAdd 1 (Fin.natAdd 2 j)=Fin.natAdd 2 (0:Fin 2) :=
          Fin.ext (by change 2+j.val=2;have H:=j.isLt;omega)
        rw [E,fourSource_right]
    · rw [boundarySources_new]
      unfold X4
      have E : Fin.natAdd 3 i=Fin.natAdd 2 (1:Fin 2) := Fin.ext (by change 3+i.val=3;have H:=i.isLt;omega)
      rw [E,fourSource_right]
  have cap4 t i j (ne : i≠j) : dot (X4 t i) (X4 t j)≤K :=
    cap t _ _ (good4 i) (good4 j) (fun E=>ne (ainj _ _ E))
  let Pnew := fun t=>orthogonalResidual (fun i=>W t (p i)) (h t) (Uold t)
  have exactP t j : (1+r t)*Pnew t j=θ t 0*new t (A 0) j+θ t 1*new t (A 1) j+r t*new t (B 0) j := by
    have E : Pnew t=coordinates (pairExteriorSources (fun i=>new t (A i)) (fun _ : Fin 1=>new t (B 0))) (γ t) := by
      unfold Pnew Uold
      rw [weighted_projection_residual_commute]
      congr
      funext i
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simp only [X3,new,pairExteriorSources_left]
      · simp only [X3,new,pairExteriorSources_right]
    rw [E]
    unfold coordinates finSum
    have T0 : γ t 0*(1+r t)=θ t 0 := γA t 0
    have T1 : γ t 1*(1+r t)=θ t 1 := γA t 1
    have T2 := γB t
    change (1+r t)*(γ t 0*new t (A 0) j+(γ t 1*new t (A 1) j+(γ t 2*new t (B 0) j+0)))=_
    grind only
  obtain ⟨J,g,gp,gm,exactTest,rate⟩ := third_boundary_score_and_rates X3 (fun t=>Z t (B 1))
    (fun t i=>new t (A i)) (fun t i=>new t (B i))
    Pold Pnew Re Rp Rq θ α (fun t i=>inv t (A i)) (fun t i=>inv t (B i))
    γ r w w2 s a K c cA c2 (vA 0) (vB 0) (vB 1) vA wp w2p rp thp ap
    (fun t i=>compact_weight_positive _ _) (fun t i=>compact_weight_positive _ _)
    γp γm θb γA γB cp cAp c2p vM ep0 eq0 det ep aN aOp aOq eL pL qL anew
    (fun i j=>by
      refine Fin.cases (bnew 0 j) (fun k=>?_) i
      have E : k.succ=(1:Fin 2) := Fin.ext (by change k.val+1=1;have H:=k.isLt;omega)
      rw [E]
      exact bnew 1 j)
    w2L uDL PoldL PnewL exactP drop DL rL s0 sA (sr _ (bg 0)) (sr _ (bg 1)) buf a0 al
    (fun t i j ij=>by rw [A4];exact cap4 _ _ _ ij) oldL err
  let sh := fun t=>t+J
  have ML (f : Nat→R) (x : R) (hh : RealConverges f x) := convergence_after_common_tail _ _ hh J
  let U := fun t=>coordinates (X4 (sh t)) (g t)
  have E t : orthogonalResidual (fun i=>W (sh t) (p i)) (h (sh t)) (U t)=coordinates (Y (sh t)) (g t) := by
    unfold U
    rw [weighted_projection_residual_commute]
  have Yeq t : (fourSource (fun i=>new t (A i)) (fun i=>new t (B i)))=Y t := by
    funext i
    refine Fin.addCases (m:=2) (n:=2) (fun i=>?_) (fun i=>?_) i
    · simp only [Y,fourSource_left]
    · simp only [Y,fourSource_right]
  obtain ⟨J',σ,ss,lim⟩ := four_balanced_physical_union_line (fun t=>W (sh t)) W0
    (fun i j=>ML _ _ (WL i j)) (fun t=>Z (sh t)) o good (fourSource A B) good4 ainj
    (fun t=>s (sh t)) K H Q S G (fun t=>sp (sh t))
    (physical_mixed_frame_tail_shift Z W o good s K H Q S G J frame)
    p ρ pi po co (fun t=>h (sh t)) g gp gm (fun i j=>by simpa only [A4] using rate i j)
    (fun t=>Re (sh t)) (fun t=>Rp (sh t)) (fun t=>Rq (sh t)) (vA 0) (vB 0) (vB 1)
    wi eh ph qh ep ep0 eq0 det
    (fun j=>ML _ _ (eL j)) (fun j=>ML _ _ (pL j)) (fun j=>ML _ _ (qL j))
    (fun t=>weight (sh t)) ω value (fun t=>wt0 (sh t)) (fun D dg=>ML _ _ (wtL D dg))
    (fun D dg j=>ML _ _ (valL D dg j)) mass F fg Fd f (fun i j=>ML _ _ (fL i j)) fn fe (fun i=>fb i 0) (fun i=>fb i 1)
    (fun t=>by change dot (Re (sh t)) (orthogonalResidual _ _ (U t))=0;rw [E,←Yeq];exact exactTest t 0)
    (fun t=>by change dot (Rp (sh t)) (orthogonalResidual _ _ (U t))=0;rw [E,←Yeq];exact exactTest t 1)
    (fun t=>by change dot (Rq (sh t)) (orthogonalResidual _ _ (U t))=0;rw [E,←Yeq];exact exactTest t 2)
  let τ := fun t=>σ t+J'+J
  have TS : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.add_lt_add_right (ss t) J') J
  exact ⟨τ,TS,fun t=>g (σ t+J'),fun t i=>AwgnFieldToolkit.le_of_lt (gp _ _),fun t=>gm _,lim⟩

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
