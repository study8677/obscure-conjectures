import AWGNThreePlaneOpposedPairOrientation
import AWGNFourteenthRankFiveTwoDisjointOpposedPairs
import AWGNFourteenthHistoryTwoCoversRankSixLine
import AWGNFourteenthHistoryOneCoverOpposedWithRetainedFullSpan
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

private def historicalCompactOn_castSites_back {m n d a b e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (eq : a=b)
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (X : HistoricalCompactOn (L.castSites eq) W0 ω v σ) : HistoricalCompactOn L W0 ω v σ := by
  cases eq
  exact X

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_four_initial_opposed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+(B.k k+B.k l)=5)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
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
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let U := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let V := joinVectors T U
  let J := joinVectors E V
  have geo z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have mp z (a : Fin (B.k z)) b : dot (v (B.A z a.succ)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z).2.1 a (Fin.castAdd f b)
  have my z (a : Fin (B.k z)) b : dot (v (B.A z a.succ)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (geo z).2.1 a (Fin.natAdd B.q b)
  have mw z a (b : Fin (B.k z)) : dot (P.W0 a) (v (B.A z b.succ))=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am z b.succ) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am z b.succ)) a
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
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent k) (B.tail_independent l)
    (fun a b=>B.ao k l kl a.succ b.succ)
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd vi
    (fun a b=>Fin.addCases (motive:=fun b=>dot (E a) (V b)=0)
      (fun b=>by simpa only [V,T,joinVectors,Fin.addCases_left] using EqRaw k ik jk a b.succ)
      (fun b=>by simpa only [V,U,joinVectors,Fin.addCases_right] using EqRaw l il jl a b.succ) b)
  have all (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) (v : ∀ a,dot (U a) x=0) a :
      dot (J a) x=0 := Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun a=>Fin.addCases (motive:=fun a=>dot (J (Fin.natAdd (B.k i+B.k j+1) a)) x=0)
        (fun a=>by simpa only [J,V,joinVectors,Fin.addCases_right,Fin.addCases_left] using t a)
        (fun a=>by simpa only [J,V,joinVectors,Fin.addCases_right] using v a) a) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans
    (all _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun b=>(dot_comm _ _).trans (mw k a b))
      (fun b=>(dot_comm _ _).trans (mw l a b)) b)
  have jy a b : dot (J a) (y b)=0 := all _ (fun a=>H.pY a b) (fun a=>my k a b) (fun a=>my l a b) a
  have kp a : dot (J a) (P.cov k).pk.val=0 := all _ (fun a=>H.pOther a k (Ne.symm ik) (Ne.symm jk)) (mp k · k) (mp l · k) a
  have lp a : dot (J a) (P.cov l).pk.val=0 := all _ (fun a=>H.pOther a l (Ne.symm il) (Ne.symm jl)) (mp k · l) (mp l · l) a
  rcases B.history_two_covers_rank_six_line k l kl P sp y yl (by omega) Lc mem inj
    (ac k (Ne.symm ik) (Ne.symm jk)) (ac l (Ne.symm il) (Ne.symm jl)) fa ji jw jy kp lp with
    done|⟨δ,ds,Y,pair⟩
  · exact Or.inl done
  · have pair' : ∃ a b : Fin 3,a≠b ∧ CompactPlaneOpposedExterior
        (Fin.cases Y.val (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>(P.cov l).pk.val)))
        (Fin.cases Y.weight (Fin.cases (P.cov k).pk.weight (fun _ : Fin 1=>(P.cov l).pk.weight))) y a b := pair
    rcases three_plane_opposed_exterior_orient pair' with p|p|p
    · obtain ⟨xz,kz,r,rp,rel,co,fy⟩ := p
      exact Or.inr (B.history_one_cover_opposed_with_retained_full_span k l kl P K0 sp y yl (by omega)
        Lc mem inj (ac k (Ne.symm ik) (Ne.symm jk)) (ac l (Ne.symm il) (Ne.symm jl)) fa
        H.pInd H.pW H.pY (EqRaw k ik jk) (EqRaw l il jl) δ ds Y xz kz r rp rel
        (co 2 (by decide) (by decide)).2 (fun a=>(fy a).2) (fun a=>H.pOther a k (Ne.symm ik) (Ne.symm jk))
        (fun a=>H.pOther a l (Ne.symm il) (Ne.symm jl)))
    · obtain ⟨xz,lz,r,rp,rel,co,fy⟩ := p
      exact Or.inr (B.history_one_cover_opposed_with_retained_full_span l k (Ne.symm kl) P K0 sp y yl (by omega)
        Lc mem inj (ac l (Ne.symm il) (Ne.symm jl)) (ac k (Ne.symm ik) (Ne.symm jk)) fa
        H.pInd H.pW H.pY (EqRaw l il jl) (EqRaw k ik jk) δ ds Y xz lz r rp rel
        (co 1 (by decide) (by decide)).2 (fun a=>(fy a).2) (fun a=>H.pOther a l (Ne.symm il) (Ne.symm jl))
        (fun a=>H.pOther a k (Ne.symm ik) (Ne.symm jk)))
    · obtain ⟨kz,lz,r,rp,rel,_,_⟩ := p
      have Y' : HistoricalCompactOn L P.W0 ω v δ := historicalCompactOn_castSites_back L ar Y
      exact Or.inr (B.rank_five_two_disjoint_opposed_pairs i j k l ij ik il jk jl kl P y yl H K0 sp rank
        δ ds Y' iz jz u up ab kz lz r rp rel)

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
