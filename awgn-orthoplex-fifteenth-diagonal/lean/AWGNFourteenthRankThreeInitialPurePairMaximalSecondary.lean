import AWGNTwoEntryThreeGuardSpaceTetrahedron
import AWGNFourteenthHistoryAndDisjointSelectedGuardFullSpan
import AWGNFourteenthHistoryAbsorbsAllGuardsOneRetainedFullSpan
import AWGNFourteenthHistoryCoversThreeSpaceWithSelectedGuards
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_maximal_secondary {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (hb : B.b=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    ∀ (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
      (σ : Nat→Nat),∀ (_ss : AwgnBisection.StrictSteps σ),
      ∀ (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
        (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ),
      ∀ (J : Fin 4→Fin (2+(B.b+f))), Function.Injective J → ∀ c : Fin 4→R,(∀ a,0<c a) →
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D d)) y)
        let wgt : Fin (2+(B.b+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
        (∀ i,wgt (J i)=0) → coordinates (fun i=>V (J i)) c=(fun _=>0) →
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) →
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) →
        (∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) →
        Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro H σ ss X J Ji c cp p w V wt zw cz bas ort full
  obtain ⟨t,tz,ex,yz,r,rp,rel⟩ :=
    two_entry_three_guard_space_tetrahedron hb p (fun d=>v (B.D d)) w y J Ji c cp zw cz bas ort full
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
  have da d b : B.D d≠Ac b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm b)
  have eg d a : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qg d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  rcases (by decide : ∀ a : Fin 2,a=0∨a=1) t with rfl|rfl
  · exact Or.inl (B.history_absorbs_all_guards_one_retained_full_span k P K0 sp y yl (by omega)
      Lc mem inj fa (ac k ki kj) da H.pInd H.pW (EqRaw k (Ne.symm ki) (Ne.symm kj)) (fun a d=>eg d a)
      (ex 1 (by decide)).1 (ex 1 (by decide)).2 yz σ ss X tz r rp rel)
  · exact Or.inr (B.history_and_disjoint_selected_guard_full_span k j kj id (fun _ _ eq=>eq) P K0 sp y yl
      (by omega) Lc (by omega) mem inj fa (ac k ki kj) da H.pInd H.pW (EqRaw k (Ne.symm ki) (Ne.symm kj))
      (fun a d=>eg d a) σ ss X (ex 0 (by decide)).2 yz tz r rp rel
      (fun d=>(dot_comm _ _).trans (qg d)) (by
        intro L' η es Y b
        let M := B.activatesSomeSites k (id : Fin B.b→Fin B.b)
        have sep U (uk : ∀ a,U≠B.A k a) (ud : ∀ d,U≠B.D d) a : U≠M a :=
          Fin.addCases (motive:=fun a=>U≠M a)
            (fun a=>by simpa only [M,activatesSomeSites,Fin.addCases_left] using uk a)
            (fun a=>by simpa only [M,activatesSomeSites,Fin.addCases_right,id_eq] using ud a) a
        exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' η es Y i j
          (fun a=>sep _ (B.dis i k (Ne.symm ki) a) (fun d=>Ne.symm (B.da d i a)))
          (fun a=>sep _ (B.dis j k (Ne.symm kj) a) (fun d=>Ne.symm (B.da d j a))) iz jz u up ab sp b))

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
