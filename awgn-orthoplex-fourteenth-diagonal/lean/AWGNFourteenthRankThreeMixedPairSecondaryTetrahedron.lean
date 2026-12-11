import AWGNThreeEntryTwoGuardSpaceTetrahedron
import AWGNFourteenthHistoryCoverTwoGuardsWithFamilyRetainedFullSpan
import AWGNFourteenthRankThreeTwoCoversTwoSelectedGuardsStage
import AWGNAlignedDisjointSampledHistoryZeroHeadFullSpan
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthTwoRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_pair_secondary_tetrahedron {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (d : Fin B.b) (Gd : Fin 2→Fin B.b) (Gi : Function.Injective Gd) (ed : ∀ a,Gd a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (gg : ∀ a,dot (v (B.D d)) (v (B.D (Gd a)))=0)
    (H : LowOneGuardInitialActivationSevenResidual B i k d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (I : Fin 4→Fin (3+(2+f))) (Ii : Function.Injective I) (c : Fin 4→R) (cp : ∀ a,0<c a) :
    let p : Fin 3→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (twoRetainedOwners k l a)).pk.val)
    let w : Fin 3→R := Fin.cases X.weight (fun a=>(P.cov (twoRetainedOwners k l a)).pk.weight)
    let V : Fin (3+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun t=>v (B.D (Gd t))) y)
    let wt : Fin (3+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wt (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,(∀ i,I i≠j)→0<wt j ∧ V j=(fun _=>0)) →
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro p w V wt zI circ bas ort full
  obtain ⟨a,b,c',ab',ac',bc',ord,az,bz,cz,c0,yz,r,rp,g,gp,eq,ind⟩ :=
    three_entry_two_guard_space_tetrahedron p (fun t=>v (B.D (Gd t))) w y I Ii c cp zI circ bas ort full
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) d P iz u up ab K0 sp y yl
  let A := B.activatesOneSites i d
  let E := B.activatesOneProbes i d
  let G := fun a=>B.D (Gd a)
  have da a b : G a≠A b := Fin.addCases (motive:=fun b=>G a≠A b)
    (fun b=>by simpa only [A,G,activatesOneSites,Fin.addCases_left] using B.da (Gd a) i b)
    (fun _=>by simpa only [A,G,activatesOneSites,Fin.addCases_right] using fun h=>ed a (B.di h)) b
  have eg a b : dot (E a) (v (G b))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (G b))=0)
    (fun a=>by simpa only [E,G,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (Gd b))
    (fun _=>by simpa only [E,G,activatesOneProbes,joinVectors,Fin.addCases_right] using gg b) a
  have gy a b : dot (v (G a)) (y b)=0 := by rw [yz];exact AwgnFieldProjection.dot_zero_right _
  have pairs : ∀ a b c : Fin 3,a.val<b.val→a≠c→b≠c→
        (a=0∧b=1∧c=2)∨(a=0∧b=2∧c=1)∨(a=1∧b=2∧c=0) := by decide
  rcases pairs a b c' ord ac' bc' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply Or.inl
    let T : Fin 1→Fin B.q := fun _=>l
    let pick : Fin (B.k l)→Sigma (fun a : Fin 1=>Fin (B.k (T a)+1)) := fun a=>⟨0,a.succ⟩
    have op : X.val=(fun a=> -(r*(P.cov k).pk.val a+coordinates (fun d=>v (G d)) g a)) :=
      funext (fun a=>by have h:=eq a;change X.val a+r*(P.cov k).pk.val a+coordinates (fun d=>v (G d)) g a=0 at h;grind only)
    have pp : dot (P.cov k).pk.val (P.cov l).pk.val=0 := by
      have h : (P.cov l).pk.val=(fun _=>0) := c0
      rw [h];exact AwgnFieldProjection.dot_zero_right _
    exact B.history_cover_two_guards_with_family_retained_full_span T (fun _ _ h=>Subsingleton.elim _ _) k
      (fun _=>kl) Gd Gi pick (B.tail_independent l) P K0 sp y yl (by omega) H.stage H.mem H.inj
      H.jdis (fun _=>Q.jdis) da H.fdis H.pInd H.pW H.pY H.pTail (fun _=>Q.pTail) eg
      σ ss X az bz r g rp gp op ind H.pJ (fun _=>Q.pJ) (fun _=>pp)
      (fun d a=>by have h : (P.cov l).pk.val=(fun _=>0) := c0;rw [h];exact AwgnFieldProjection.dot_zero_right _)
      (fun a=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _) gy
  · apply Or.inl
    let T : Fin 1→Fin B.q := fun _=>k
    let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (T a)+1)) := fun a=>⟨0,a.succ⟩
    have op : X.val=(fun a=> -(r*(P.cov l).pk.val a+coordinates (fun d=>v (G d)) g a)) :=
      funext (fun a=>by have h:=eq a;change X.val a+r*(P.cov l).pk.val a+coordinates (fun d=>v (G d)) g a=0 at h;grind only)
    exact B.history_cover_two_guards_with_family_retained_full_span T (fun _ _ h=>Subsingleton.elim _ _) l
      (fun _=>Ne.symm kl) Gd Gi pick (B.tail_independent k) P K0 sp y yl (by omega) H.stage H.mem H.inj
      Q.jdis (fun _=>H.jdis) da H.fdis H.pInd H.pW H.pY Q.pTail (fun _=>H.pTail) eg
      σ ss X az bz r g rp gp op ind Q.pJ (fun _=>H.pJ)
      (fun a=>by have h : (P.cov k).pk.val=(fun _=>0) := c0;rw [h];exact AwgnFieldProjection.dot_zero_right _)
      (fun d a=>by have h : (P.cov k).pk.val=(fun _=>0) := c0;rw [h];exact AwgnFieldProjection.dot_zero_right _)
      (fun a=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _) gy
  · apply Or.inr
    let τ := fun t=>H.stage.σ (σ t)
    have ts := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
    let Ps := P.rebase τ ts
    have ys a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
      limit_along_strict_steps _ _ (yl a b) τ ts
    obtain ⟨DI,DW,DY,mg,mi,fd,lift,L',_,_⟩ :=
      B.rank_three_two_covers_two_selected_guards_stage Ps k l kl Gd Gi az bz r g rp gp eq ind K0 (fun t=>sp (τ t)) y ys
        (fun a=>by rw [yz];exact AwgnFieldProjection.dot_zero_right _) gy
    let M := entryJoin3 (B.A k) (B.A l) G
    have mA a b : M a≠A b := by
      refine Fin.addCases (motive:=fun a=>M a≠A b) ?_ ?_ a
      · intro a
        refine Fin.addCases (motive:=fun a=>M (Fin.castAdd 2 a)≠A b) ?_ ?_ a
        · intro a;simpa only [M,entryJoin3_left] using H.jdis a b
        · intro a;simpa only [M,entryJoin3_middle] using Q.jdis a b
      · intro a;simpa only [M,entryJoin3_right] using da a b
    have ED a b := (dot_comm _ _).trans (lift (E a) ((dot_comm _ _).trans (Q.pJ a))
      (fun t=>(dot_comm _ _).trans (eg a t))
      (fun t=>(dot_comm _ _).trans (H.pTail a t.succ))
      (fun t=>(dot_comm _ _).trans (Q.pTail a t.succ)) b)
    exact aligned_disjoint_sampled_history_zero_head_full_span H.stage σ ss X c0 L' (by omega) (by omega)
      H.mem H.inj mg mi mA B.F B.fm B.fi H.fdis fd y yl (by omega) H.pInd H.pW H.pY DI DW DY ED (by
        intro L'' δ ds Y a
        have sep U (uk : ∀ a,U≠B.A k a) (ul : ∀ a,U≠B.A l a) (ug : ∀ d,U≠G d) b : U≠M b := by
          refine Fin.addCases (motive:=fun b=>U≠M b) ?_ ?_ b
          · intro b
            refine Fin.addCases (motive:=fun b=>U≠M (Fin.castAdd 2 b)) ?_ ?_ b
            · intro b;simpa only [M,entryJoin3_left] using uk b
            · intro b;simpa only [M,entryJoin3_middle] using ul b
          · intro b;simpa only [M,entryJoin3_right] using ug b
        exact B.mixed_pair_historical_cross P i d iz u up ab L'' δ ds Y
          (fun t=>sep _ (B.dis i k (Ne.symm ki) t) (B.dis i l (Ne.symm li) t)
            (fun a=>Ne.symm (B.da (Gd a) i t)))
          (sep _ (B.da d k) (B.da d l) (fun a e=>ed a (B.di e.symm))) sp a) P.WL sp P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
