import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFivePairsOneRegularMultiRoutesSevenResidual
import AWGNDualSimplexSingletonPhysicalTargetSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 11500000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.positive_span_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin 5→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0)
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (r t : Fin 5) (rt : r≠t) (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0)
    (c d : R) (cp : 0<c) (dp : 0<d) (dep : ∀ j,(P.pk r).val j= -(c*(P.pk t).val j+d*v D j))
    (polI : CoordinateIndependent (Fin.cases (P.pk t).val (fun _ : Fin 1=>v D)))
    (orthLim : ∀ i,dot (v (A i 1)) (P.pk t).val=0)
    (rest : ∀ i,i≠r→i≠t→0<(P.pk i).weight ∧ (P.pk i).val=(fun _=>0))
    (fy : ∀ i,y i=(fun _=>0)) :
    let sites := entryJoin3 (A r) (A t) (fun _ : Fin 1=>D)
    let ix := spare_three_of_fiveSevenResidual r t
    ∃ σ,StrictSteps σ ∧ ∃ γ : Nat→Fin 5→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges ((3+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (sites i)) (γ t))
        (Fin.addCases (m:=3) (fun k=>coordinates (fun i=>Z (σ t) (A (ix k) i)) ((P.pk (ix k)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro sites ix
  have kr k : ix k≠r := (spare_three_of_five_validSevenResidual r t k rt).1
  have kt k : ix k≠t := (spare_three_of_five_validSevenResidual r t k rt).2
  have ixI : Function.Injective ix := fun i j e=>spare_three_of_five_injectiveSevenResidual r t i j rt e
  let W := P.W0
  let Hq : Fin 2→Fin (n+7)→R := Fin.cases (P.pk t).val (fun _ : Fin 1=>v D)
  let Hbase := fun i : Fin 5=>v (A i 1)
  let Hab : Fin 2→Fin (n+7)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v (A t 1))
  let E : Fin 4→Fin (n+7)→R := Fin.cases (motive:=fun _ : Fin 4=>Fin (n+7)→R) (P.pk t).val
    (Fin.cases (motive:=fun _ : Fin 3=>Fin (n+7)→R) (v D)
      (Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun i : Fin 1=>v (A r i.succ)) (fun i : Fin 1=>v (A t i.succ))))
  have equiv : E=joinVectors Hq Hab := by
    funext i
    have cover : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases cover i with e|e|e|e <;> subst i <;> rfl
  have HqOr i j : dot (Hq i) (Hbase j)=0 :=
    Fin.cases (motive:=fun i=>dot (Hq i) (Hbase j)=0)
      (by exact (dot_comm _ _).trans (orthLim j)) (fun _=>(dot_comm _ _).trans (DE j)) i
  have Hpos i : 0<dot (Hbase i) (Hbase i) := by
    have S : v (A i 1)=(fun j=>(-P.c i)*v (A i 0) j) := by
      funext j;rw [P.op];grind only
    dsimp only [Hbase]
    rw [S,dot_scale_left_real,dot_scale_right_real]
    have K := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (P.cp i) (P.cp i)) (ep i)
    grind only
  have HabI : CoordinateIndependent Hab := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i
      refine Fin.cases (motive:=fun i=>dot (Hab i) (Hab i)≠0) ?_ (fun _=>?_) i
      · change dot (Hbase r) (Hbase r)≠0
        have L:=Hpos r
        grind only
      · change dot (Hbase t) (Hbase t)≠0
        have L:=Hpos t
        grind only
    · intro i j
      refine Fin.cases (motive:=fun i=>i≠j→dot (Hab i) (Hab j)=0) ?_ ?_ i
      · refine Fin.cases (motive:=fun j=>(0:Fin 2)≠j→dot (Hab 0) (Hab j)=0) ?_ ?_ j
        · intro h;exact False.elim (h rfl)
        · exact fun _ _=>pairOr r t rt
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→dot (Hab i.succ) (Hab j)=0) ?_ ?_ j
        · exact fun _=>pairOr t r (Ne.symm rt)
        · intro j h
          exact False.elim (h (congrArg Fin.succ (Subsingleton.elim i j)))
  have JOr i j : dot (Hq i) (Hab j)=0 := Fin.cases (motive:=fun j=>dot (Hq i) (Hab j)=0)
    (HqOr i r) (fun _=>HqOr i t) j
  have Ei : CoordinateIndependent E := by
    rw [equiv]
    exact AwgnFieldProjection.independent_orthogonal_join Hq Hab polI HabI JOr
  let tail := joinVectors Hq Hbase
  have TI : CoordinateIndependent tail := AwgnFieldProjection.independent_orthogonal_join _ _ polI EI HqOr
  let geo := physical_mixed_frame_limit_geometry P.W W P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D0 (h : D0∈base) i : dot (W i) (v D0)=0 := geo.2.1 _ h _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ h) i
  have wn i j : dot (W i) (tail j)=0 := by
    refine Fin.addCases (motive:=fun j=>dot (W i) (tail j)=0) ?_ ?_ j
    · intro j
      have H : dot (W i) (Hq j)=0 := Fin.cases (motive:=fun j=>dot (W i) (Hq j)=0)
        ((P.pk t).Wval i) (fun _=>norm _ dg i) j
      simpa only [tail,joinVectors,Fin.addCases_left] using H
    · intro j
      simpa only [tail,joinVectors,Fin.addCases_right,Hbase] using norm _ (ag j 1) i
  let head := joinVectors W tail
  have HI : CoordinateIndependent head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 TI wn
  have span (x : Fin (n+7)→R) (xW : ∀ i,dot (W i) x=0) (xE : ∀ i,dot (E i) x=0)
      (xC : ∀ k j,dot (v (A (ix k) j)) x=0) : x=(fun _=>0) := by
    have qO i : dot (Hq i) x=0 := by
      have H := xE (Fin.castAdd 2 i)
      rwa [equiv,joinVectors,Fin.addCases_left] at H
    have abO i : dot (Hab i) x=0 := by
      have H := xE (Fin.natAdd 2 i)
      rwa [equiv,joinVectors,Fin.addCases_right] at H
    have ax i : dot (Hbase i) x=0 := by
      rcases spare_three_of_five_coversSevenResidual r t i rt with h|h|⟨k,h⟩
      · subst i;exact abO 0
      · subst i;exact abO 1
      · rw [h];exact xC k 1
    have oH i : dot (head i) x=0 := by
      refine Fin.addCases (motive:=fun i=>dot (head i) x=0) ?_ ?_ i
      · intro i;simpa only [head,joinVectors,Fin.addCases_left] using xW i
      · intro i
        have H : dot (tail i) x=0 := Fin.addCases (motive:=fun i=>dot (tail i) x=0)
          (fun i=>by simpa only [tail,joinVectors,Fin.addCases_left] using qO i)
          (fun i=>by simpa only [tail,joinVectors,Fin.addCases_right] using ax i) i
        simpa only [head,joinVectors,Fin.addCases_right] using H
    obtain ⟨_,Rdot,_⟩ := fixed_normal_subspace_dot_compression (d:=0) head HI
    have H := Rdot x x oH
    unfold dot at H
    rw [AwgnFieldProjection.finSum_zero_size] at H
    exact funext (AwgnFieldProjection.dot_self_eq_zero x H.symm)
  let good := fun D=>D∈base
  let pk := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
  have rate i (z : (P.pk i).weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (A i) s K P.H P.Q P.Sa P.Ga P.frame v (pk i)) :=
    physical_divergent_pair_centered_rates_sevenResidual P.W P.W0 P.WL Z P.o good (A i) (ag i) s K P.H P.Q P.Sa P.Ga P.frame
      v (P.pk i) z (P.c i) (P.cp i) (P.op i) (ep i) (fun j=>P.iv _ (ag i j))
  obtain ⟨RA⟩ := rate r rz
  obtain ⟨RB⟩ := rate t tz
  have anti j : (pk r).val j+c*(pk t).val j+d*v D j=0 := by
    change (P.pk r).val j+c*(P.pk t).val j+d*v D j=0
    rw [dep]
    grind only
  have f0 i j : RealConverges (fun t=>Z t (F i) j) 0 := by
    have H:=P.yf i j
    rw [fy i] at H
    exact H
  obtain ⟨σ,ss,γ,γp,γm,edges⟩ := dual_simplex_singleton_positive_span_targets_sevenResidual (fun _ : Fin 3=>1)
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga K0 sp P.frame (A r) (A t) D (fun k=>A (ix k))
    (ag r) (ag t) dg (fun k=>ag (ix k)) (ai r) (ai t) (dis t r (Ne.symm rt)) (da r) (da t)
    (fun k=>dis _ _ (kr k)) (fun k=>dis _ _ (kt k)) (fun k j=>Ne.symm (da (ix k) j))
    (fun i j ne=>dis _ _ (fun h=>ne (ixI h))) v ω dz (pk r) (pk t) (fun k=>pk (ix k))
    RA RB rz tz (fun k=>az (ix k)) (fun k=>(rest (ix k) (kr k) (kt k)).1)
    (fun k j=>congrFun (rest (ix k) (kr k) (kt k)).2 j) (fun k=>l (ix k)) (fun k=>lp (ix k)) (fun k=>lz (ix k))
    F fg (fun i=>fd i r) (fun i=>fd i t) (fun i=>Ne.symm (df i)) (fun i k=>fd i (ix k)) f0
    c d cp dp anti Ei span P.iw P.iv
  exact ⟨σ,ss,γ,γp,γm,edges⟩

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
