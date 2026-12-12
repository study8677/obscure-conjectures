import AWGNFourteenthMixedTriangleThenPurePairFullSpan
import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthHistoryAbsorbsSelectedGuardsOneRetainedFullSpan
import AWGNFourteenthHistoryAndDisjointSelectedGuardFullSpan
import AWGNTwoEntryTwoGuardPlaneTriangle
import AWGNFourteenthGuardTriangleHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_covers_one_guard_then_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+B.k k=3)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (_qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (_dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (_qk : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (_dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (qg : ∀ a,dot (P.cov j).pk.val (v (B.D (G a)))=0) (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    ∀ (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d))
        (B.guardTriangleNormals P i j d)),
      ∀ (σ : Nat→Nat), ∀ (_ss : StrictSteps σ), ∀ (X : HistoricalCompactOn L P.W0 ω v σ),
      ∀ (J : Fin 3→Fin (2+(2+f))), Function.Injective J → ∀ c : Fin 3→R,(∀ a,0<c a) →
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun t=>v (B.D (G t))) y)
        let wgt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        (∀ i,wgt (J i)=0) → coordinates (fun i=>V (J i)) c=(fun _=>0) →
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) →
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) →
        (∀ j,(∀ i,J i≠j)→0<wgt j ∧ V j=(fun _=>0)) →
        Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro L σ ss X J Ji c cp p w V wgt iz' cz bas ort full
  obtain ⟨EI,EW,ext,ag,ai,sep,_⟩ :=
    B.rank_guard_triple_general_stage P i j ij d iz jz tri ind K0 sp y yl
  let E := B.guardTriangleNormals P i j d
  let Geo := fun (z : Fin B.q) (N : Nat) (picker : Fin N→Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun a=>⟨z,picker a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (Geo z 1 (fun _=>a)).2.1 0 (Fin.castAdd f b)
  have er a b : dot (E a) (v (B.A k b))=0 := ext _
    ((dot_comm _ _).trans (MC k b j))
    ((dot_comm _ _).trans (B.ed k b d))
    (fun t=>B.ao i k (Ne.symm ki) t.succ b)
    (fun t=>B.ao j k (Ne.symm kj) t.succ b) a
  have eg a g : dot (E a) (v (B.D (G g)))=0 :=
    ext _ (qg g) (dg g) (fun t=>B.ed i t.succ (G g)) (fun t=>B.ed j t.succ (G g)) a
  have fd a := sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have kd b := sep _ (B.dis k i ki b) (B.dis k j kj b) (Ne.symm (B.da d k b))
  have gd' g := sep _ (B.da (G g) i) (B.da (G g) j) (fun h=>gd g (B.di h))
  obtain ⟨t,tz,et,yz,r0,rp,bal⟩ :=
    two_entry_two_guard_plane_triangle p (fun g=>v (B.D (G g))) w y J Ji c cp iz' cz bas ort full
  rcases (by decide : ∀ a : Fin 2,a=0∨a=1) t with rfl|rfl
  · exact Or.inl (B.history_absorbs_selected_guards_one_retained_full_span k G Gi P K0 sp y yl (by omega)
      L ag ai fd kd gd' EI EW er eg (et 1 (by decide)).1 (et 1 (by decide)).2 yz σ ss X tz r0 rp bal)
  · exact Or.inr (B.history_and_disjoint_selected_guard_full_span k j kj G Gi P K0 sp y yl (by omega)
      L (by omega) ag ai fd kd gd' EI EW er eg σ ss X (et 0 (by decide)).2 yz tz r0 rp bal
      (fun a=>(dot_comm _ _).trans (qg a)) (by
        intro L' δ ds Y a
        let M := B.activatesSomeSites k G
        have ap U (uk : ∀ b,U≠B.A k b) (ug : ∀ g,U≠B.D (G g)) b : U≠M b :=
          Fin.addCases (motive:=fun b=>U≠M b)
            (fun b=>by simpa only [M,activatesSomeSites,Fin.addCases_left] using uk b)
            (fun b=>by simpa only [M,activatesSomeSites,Fin.addCases_right] using ug b) b
        exact B.guard_triangle_historical_cross P i j d iz jz tri L' δ ds Y
          (fun t=>ap _ (B.dis i k (Ne.symm ki) t) (fun g=>Ne.symm (B.da (G g) i t)))
          (fun t=>ap _ (B.dis j k (Ne.symm kj) t) (fun g=>Ne.symm (B.da (G g) j t)))
          (ap _ (B.da d k) (fun g h=>gd g (B.di h.symm))) sp a))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
