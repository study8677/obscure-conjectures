import AWGNThreePlaneOpposedPairOrientation
import AWGNFourteenthHistoryTwoCoversRankSixLine
import AWGNFourteenthHistoryOneCoverOpposedWithRetainedFullSpan
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivationWithLineage
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_two_covers_line_full_closure {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j k : Fin B.q) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+B.k j+B.k k=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ u l,B.A k u≠A l)
    (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (E a) (v (B.A k u))=0)
    (Ej : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (Ek : ∀ a,dot (E a) (P.cov k).pk.val=0)
    (historical_cross : ∀ δ : Nat→Nat,∀ _ds : StrictSteps δ,
      ∀ R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites j k) (B.opposedProbes j k (P.cov k).pk.val),
      ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ S : Nat→Nat,StrictSteps S → (∀ t,R'.σ (δ t)=L.σ (S t)) → ∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let V := joinVectors T U
  let J := joinVectors E V
  have vi := AwgnFieldProjection.independent_orthogonal_join T U (B.tail_independent j) (B.tail_independent k)
    (fun a b=>B.ao j k jk a.succ b.succ)
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ ei vi
    (fun a b=>Fin.addCases (motive:=fun b=>dot (E a) (V b)=0)
      (fun b=>by simpa only [V,T,joinVectors,Fin.addCases_left] using jE a b.succ)
      (fun b=>by simpa only [V,U,joinVectors,Fin.addCases_right] using kE a b.succ) b)
  let g (z : Fin B.q) (b : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have mp z b i : dot (v (B.A z b)) (P.cov i).pk.val=0 := by
    simpa only [Fin.addCases_left] using (g z b).2.1 0 (Fin.castAdd f i)
  have my z b i : dot (v (B.A z b)) (y i)=0 := by
    simpa only [Fin.addCases_right] using (g z b).2.1 0 (Fin.natAdd B.q i)
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame
  have mw z a b : dot (P.W0 a) (v (B.A z b))=0 := phy.2.1 _ (B.am z b) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am z b)) a
  have all (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) (v : ∀ a,dot (U a) x=0) a :
      dot (J a) x=0 := Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>Fin.addCases (motive:=fun a=>dot (J (Fin.natAdd e a)) x=0)
        (fun a=>by simpa only [J,V,joinVectors,Fin.addCases_left,Fin.addCases_right] using t a)
        (fun a=>by simpa only [J,V,joinVectors,Fin.addCases_right] using v a) a) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans
    (all _ (fun b=>(dot_comm _ _).trans (ew a b)) (fun b=>(dot_comm _ _).trans (mw j a b.succ))
      (fun b=>(dot_comm _ _).trans (mw k a b.succ)) b)
  have jy a b : dot (J a) (y b)=0 := all _ (ey · b) (fun a=>my j a.succ b) (fun a=>my k a.succ b) a
  have jp a : dot (J a) (P.cov j).pk.val=0 := all _ Ej (fun a=>mp j a.succ j) (fun a=>mp k a.succ j) a
  have kp a : dot (J a) (P.cov k).pk.val=0 := all _ Ek (fun a=>mp j a.succ k) (fun a=>mp k a.succ k) a
  rcases B.history_two_covers_rank_six_line j k jk P sp y yl (by omega) L ag ai jd kd fd ji jw jy jp kp with
    win|⟨σ,ss,X,pair⟩
  · exact Or.inl win
  · apply Or.inr
    have pair' : ∃ a b : Fin 3,a≠b ∧ CompactPlaneOpposedExterior
        (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))) y a b := pair
    rcases three_plane_opposed_exterior_orient pair' with h|h|h
    · obtain ⟨xz,jz,u,up,h,ex,fy⟩ := h
      exact B.history_one_cover_opposed_with_retained_full_span j k jk P K0 sp y yl (by omega)
        L ag ai jd kd fd ei ew ey jE kE σ ss X xz jz u up h
        (ex 2 (by decide) (by decide)).2 (fun a=>(fy a).2) Ej Ek
    · obtain ⟨xz,kz,u,up,h,ex,fy⟩ := h
      exact B.history_one_cover_opposed_with_retained_full_span k j (Ne.symm jk) P K0 sp y yl (by omega)
        L ag ai kd jd fd ei ew ey kE jE σ ss X xz kz u up h
        (ex 1 (by decide) (by decide)).2 (fun a=>(fy a).2) Ek Ej
    · obtain ⟨jz,kz,u,up,opp,_,_⟩ := h
      obtain ⟨H⟩ := B.pair_opposed_initial_blend j k jk P jz kz u up opp K0 sp y yl
      let M := B.opposedSites j k
      let D := B.opposedProbes j k (P.cov k).pk.val
      let Q := H.stageAfter sp 0
      have off t : Q.σ t=t+H.J := rfl
      obtain ⟨La,Ra,time,⟨q,qs,qt⟩,Xa,xe,_⟩ := align_historical_offset_activation_with_lineage L Q H.J off σ ss X
      let Ra' := Ra.withExactScheduleSix La.σ time
      obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
      let X' := Xa.along δ ds
      have xe' : X'.val=X.val := xe
      have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X j k jd kd jz kz u up opp sp
      let S := fun t=>σ (q (δ t))
      have Sst : StrictSteps S := strict_steps_compose_sequences σ _ ss (strict_steps_compose_sequences q δ qs ds)
      have Sclock t : Ra'.σ (δ t)=L.σ (S t) := qt (δ t)
      have yE := historical_cross δ ds Ra' Y S Sst Sclock
      have ed a b : dot (E a) (D b)=0 := Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (Ek a)
        (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
          (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using jE a b.succ)
          (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using kE a b.succ) b) b
      let N := joinVectors E D
      have ni := AwgnFieldProjection.independent_orthogonal_join E D ei H.pInd ed
      have nw a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
        (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using ew a b)
        (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using H.pW a b) b
      have mx (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (d : ∀ a,dot (D a) x=0) a : dot (N a) x=0 :=
        Fin.addCases (motive:=fun a=>dot (N a) x=0)
          (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using e a)
          (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using d a) a
      have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jd a b)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using kd a b) a
      exact aligned_two_history_arbitrary_arity_full_span_terminal_seven La Ra time δ ds X' Y
        (by omega) (by omega) ag H.mem ai H.inj ma B.F B.fm B.fi fd H.fdis y yl
        (by omega) ni nw (mx _ X'.orthE (by simpa only [xe'] using xD))
        (mx _ yE Y.orthE) (fun a b=>mx _ (ey · b) (H.pY · b) a) P.WL sp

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
