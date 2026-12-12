import AWGNFourteenthHistoryCoversThreeSpaceWithSelectedGuards
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_three_space {m n f h b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (hi : ∀ a,I a≠i) (hj : ∀ a,I a≠j)
    (pick : Fin b→Sigma (fun a : Fin q=>Fin (B.k (I a)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+b=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness ((q+1)+B.b) (fun D=>D∈base) Z B.F ((q+1)+(B.b+f)-3)) ∨
    ∃ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
          (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
        let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin (q+1)→Fin (n+7)→R)
        let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin (q+1)→R)
        let V : Fin ((q+1)+(B.b+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D d)) y)
        let wgt : Fin ((q+1)+(B.b+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
        ∃ (a : Nat) (J : Fin (a+1)→Fin ((q+1)+(B.b+f))) (c : Fin (a+1)→R),
          1≤a ∧ a≤3 ∧ Function.Injective J ∧ (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
          (a=3→∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz u up ab K0 sp y yl
  let A := B.opposedSites i j
  let q := (P.cov j).pk.val
  let E := B.opposedProbes i j q
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  have ac z (zi : z≠i) (zj : z≠j) a b : B.A z a≠Ac b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi _ a)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj _ a) (Fin.cast ar.symm b)
  have fa a b : B.F a≠Ac b := H.fdis a _
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let J := joinVectors E T
  have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have mp a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f b)
  have my a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q b)
  have mw a b : dot (P.W0 a) (T b)=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am _ (pick b).2) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have core z b : dot (v (B.A z b)) (P.cov j).pk.val=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
    simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f j)
  have EqRaw z (iz : i≠z) (jz : j≠z) a b : dot (E a) (v (B.A z b))=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0)
      ((dot_comm _ _).trans (core z b)) ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z iz a.succ b)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z jz a.succ b) a
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd ti
    (fun a b=>EqRaw (I (pick b).1) (Ne.symm (hi _)) (Ne.symm (hj _)) a (pick b).2)
  have all (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a :
      dot (J a) x=0 := Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using t a) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans
    (all _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun b=>(dot_comm _ _).trans (mw a b)) b)
  have jy a b : dot (J a) (y b)=0 := all _ (fun a=>H.pY a b) (fun a=>my a b) a
  have cp k a : dot (J a) (P.cov (I k)).pk.val=0 :=
    all _ (fun a=>H.pOther a (I k) (hi k) (hj k)) (mp · (I k)) a
  have da d b : B.D d≠Ac b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm b)
  have eg d a : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qg d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have jg a d : dot (J a) (v (B.D d))=0 :=
    all _ (eg d) (fun b=>B.ed _ (pick b).2 d) a
  rcases B.history_covers_three_space_with_selected_guards I Ii pick P sp y yl (by omega) Lc mem inj
    (fun k=>ac (I k) (hi k) (hj k)) fa id (fun _ _ h=>h) da ji jw jy cp jg with ok|⟨σ,ss,X,c⟩
  · exact Or.inl ok
  · exact Or.inr ⟨H,σ,ss,X,c⟩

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
