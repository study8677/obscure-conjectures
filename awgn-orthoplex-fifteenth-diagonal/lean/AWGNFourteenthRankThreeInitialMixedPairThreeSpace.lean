import AWGNFourteenthHistoryCoversThreeSpaceWithSelectedGuards
import AWGNFourteenthLowOneGuardInitialActivationSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_three_space {m n f h b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (ed : ∀ a,G a≠d)
    (I : Fin (q+1)→Fin B.q) (Ii : Function.Injective I) (hi : ∀ a,I a≠i)
    (pick : Fin b→Sigma (fun a : Fin (q+1)=>Fin (B.k (I a)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+b=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    Nonempty (DependentSizedSubtargetWitness (((q+1)+1)+2) (fun D=>D∈base) Z B.F (((q+1)+1)+(2+f)-3)) ∨
    ∃ H : LowOneGuardInitialActivationSevenResidual B i (I 0) d P y,
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn H.stage P.W0 ω v σ,
        let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin ((q+1)+1)→Fin (n+7)→R)
        let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin ((q+1)+1)→R)
        let V : Fin (((q+1)+1)+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun a=>v (B.D (G a))) y)
        let wgt : Fin (((q+1)+1)+(2+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        ∃ (a : Nat) (J : Fin (a+1)→Fin (((q+1)+1)+(2+f))) (c : Fin (a+1)→R),
          1≤a ∧ a≤3 ∧ Function.Injective J ∧ (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
          (a=3→∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  classical
  let stage (k : Fin (q+1)) := Classical.choice
    (B.low_one_guard_initial_activation i (I k) (Ne.symm (hi k)) d P iz u up ab K0 sp y yl)
  let H := stage 0
  let E := B.activatesOneProbes i d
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
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd ti
    (fun a b=>(stage (pick b).1).pTail a (pick b).2)
  have all (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a :
      dot (J a) x=0 := Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using t a) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans
    (all _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun b=>(dot_comm _ _).trans (mw a b)) b)
  have jy a b : dot (J a) (y b)=0 := all _ (fun a=>H.pY a b) (fun a=>my a b) a
  have cp k a : dot (J a) (P.cov (I k)).pk.val=0 :=
    all _ (fun a=>(stage k).pJ a) (mp · (I k)) a
  let A := B.activatesOneSites i d
  have gd e a : B.D (G e)≠A a := Fin.addCases (motive:=fun a=>B.D (G e)≠A a)
    (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da (G e) i a)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>ed e (B.di h)) a
  have eg e a : dot (E a) (v (B.D (G e)))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D (G e)))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ (G e))
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dg e) a
  have jg a e : dot (J a) (v (B.D (G e)))=0 := all _ (eg e) (fun b=>B.ed _ (pick b).2 (G e)) a
  rcases B.history_covers_three_space_with_selected_guards I Ii pick P sp y yl (by omega) H.stage H.mem H.inj
    (fun k=>(stage k).jdis) H.fdis G Gi gd ji jw jy cp jg with ok|⟨σ,ss,X,c⟩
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
