import AWGNHistoryCoverOppositionWithRetainedHistoryFullSpanExactClock
import AWGNFourteenthRankFourMixedThenPureRetainedComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.aligned_histories_with_cover_line_complete_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (c : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : (e+h')+B.k c=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {D : Fin h'→Fin (n+7)→R}
    (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (Ra : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,Ra.σ t=La.σ t)
    (δ : Nat→Nat) (ds : StrictSteps δ) (X' : HistoricalCompactOn La P.W0 ω v δ)
    (Y : HistoricalCompactOn (Ra.withExactScheduleSix La.σ time) P.W0 ω v δ)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (rmem : ∀ a,M a∈base) (rinj : Function.Injective M) (ma : ∀ a b,M a≠A b)
    (fd : ∀ u a,B.F u≠A a) (rf : ∀ u a,B.F u≠M a)
    (cA : ∀ u a,B.A c u≠A a) (cM : ∀ u a,B.A c u≠M a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0) (ey : ∀ a b,dot (E a) (y b)=0)
    (DI : CoordinateIndependent D) (DW : ∀ a b,dot (P.W0 a) (D b)=0) (dy : ∀ a b,dot (D a) (y b)=0)
    (ED : ∀ a b,dot (E a) (D b)=0)
    (ec : ∀ a,dot (E a) (P.cov c).pk.val=0) (dc : ∀ a,dot (D a) (P.cov c).pk.val=0)
    (et : ∀ a (u : Fin (B.k c)),dot (E a) (v (B.A c u.succ))=0) (dt : ∀ a (u : Fin (B.k c)),dot (D a) (v (B.A c u.succ))=0)
    (xD : ∀ a,dot (D a) X'.val=0) (yE : ∀ a,dot (E a) Y.val=0)
    (rightCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 A (B.A c) (fun i : Fin 0=>Fin.elim0 i))
      (joinVectors (Fin.cases (P.cov c).pk.val (joinVectors E (fun i : Fin (B.k c)=>v (B.A c i.succ))))
        (fun i : Fin 0=>v (Fin.elim0 i))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,La.σ (δ (χ t))=Stage.σ (η t))→∀ a,dot (D a) Z'.val=0)
    (leftCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 M (B.A c) (fun i : Fin 0=>Fin.elim0 i))
      (joinVectors (Fin.cases (P.cov c).pk.val (joinVectors D (fun i : Fin (B.k c)=>v (B.A c i.succ))))
        (fun i : Fin 0=>v (Fin.elim0 i))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,La.σ (δ (χ t))=Stage.σ (η t))→∀ a,dot (E a) Z'.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  let Ra' := Ra.withExactScheduleSix La.σ time
  let J := joinVectors E D
  let T := fun a : Fin (B.k c)=>v (B.A c a.succ)
  let C := (P.cov c).pk
  have ji := AwgnFieldProjection.independent_orthogonal_join _ _ EI DI ED
  have mix x (e : ∀ a,dot (E a) x=0) (d : ∀ a,dot (D a) x=0) a : dot (J a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using d a) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (EW a b)) (fun b=>(dot_comm _ _).trans (DW a b)) b)
  have jy a b : dot (J a) (y b)=0 := mix _ (ey · b) (dy · b) a
  have jz a : dot (J a) Y.val=0 := mix _ yE Y.orthE a
  have jt a b : dot (J a) (T b)=0 := mix _ (et · b) (dt · b) a
  have jc a : dot (J a) C.val=0 := mix _ ec dc a
  let geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  let pg := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k c)=>⟨c,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tw a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am c b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am c b.succ)) a
  have ty a b : dot (T a) (y b)=0 := by simpa only [T,Fin.addCases_right] using pg.2.1 a (Fin.natAdd B.q b)
  have tc a : dot (T a) C.val=0 := by simpa only [T,C,Fin.addCases_left] using pg.2.1 a (Fin.castAdd f c)
  have tx a : dot (T a) X'.val=0 :=
    X'.orthogonalPositiveCore _ (B.am c) (B.az c) cA (B.l c) (B.lp c) (B.lz c) a.succ
  have tz a : dot (T a) Y.val=0 :=
    Y.orthogonalPositiveCore _ (B.am c) (B.az c) cM (B.l c) (B.lp c) (B.lz c) a.succ
  let V := joinVectors J T
  have vi := AwgnFieldProjection.independent_orthogonal_join _ _ ji (B.tail_independent c) jt
  have vw a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using jw a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using tw a b) b
  let P' := joinVectors P.W0 V
  have pI := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 vi vw
  have len : n+6=n+((e+h')+B.k c) := by omega
  let N := fun a : Fin (n+6)=>P' (Fin.cast len a)
  have ni := independent_rows_cast len P' pI
  have lift x (e : ∀ a,dot (J a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using t a) a
  have norm x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (P' a) x=0)
      (fun a=>by simpa only [P',joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [P',joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  rcases aligned_two_histories_one_cover_line La Ra time δ ds X' Y C mem rmem (B.am c)
    (fun a b=>Ne.symm (ma b a)) (fun a b=>Ne.symm (cA b a)) (fun a b=>Ne.symm (cM b a))
    sp B.F B.fm B.fi fd rf (B.fa · c) y yl N ni
    (norm _ X'.orthW (lift _ (mix _ X'.orthE xD) tx)) (norm _ Y.orthW (lift _ jz tz))
    (norm _ C.Wval (lift _ jc tc))
    (fun a=>norm _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (lift _ (jy · a) (ty · a))) with win|circ
  · exact Or.inl win
  · rcases three_plane_opposed_exterior_orient circ with h|h|h
    · obtain ⟨xz,yz,u,up,rel,ex,fy⟩ := h
      have anti : X'.val=(fun a=> -(u*Y.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact Or.inr (Or.inl (aligned_two_history_exact_opposition_retained_full_span La Ra time δ ds X' Y
        (by omega) (by omega) mem rmem inj rinj ma (B.A c) (B.am c) cA cM
        (B.az c) (B.l c) (B.lp c) (B.lz c) C B.F B.fm B.fi fd rf (B.fa · c) y yl (by omega)
        ji jw jz jy (fun a=>(fy a).2) xz yz u up anti jt (fun a=>(dot_comm _ _).trans (tz a)) jc
        (ex 2 (by decide) (by decide)).2 (B.tail_independent c) tw ty tc P.WL sp P.iw P.iv))
    · obtain ⟨xz,pz,u,up,rel,ex,fy⟩ := h
      have anti : X'.val=(fun a=> -(u*C.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      have nc t : Ra'.σ t=La.σ t := rfl
      exact Or.inr (Or.inr (history_cover_opposition_with_retained_history_full_span_exact_clock La Ra' nc δ ds X' Y
        (B.A c) C (Classical.choice ((P.cov c).centered P.WL P.frame (B.am c) pz (B.lp c) (B.lm c) (B.lz c)
          (fun u t=>P.iv _ (B.am c u) t))) mem inj rmem rinj (by omega) (B.am c) (B.ai c)
        ma (fun a b=>Ne.symm (cM b a)) (fun a b=>Ne.symm (cA b a)) B.F B.fm B.fi fd rf (B.fa · c)
        y yl K0 sp P.WL P.iw P.iv u up xz pz anti (by omega)
        EI EW ey (B.tail_independent c) tw ty et ec tc (fun a=>(fy a).2)
        ED (fun a b=>(dot_comm _ _).trans (dt b a)) (fun b=>(dot_comm _ _).trans (dc b))
        DI DW dy yE tz (ex 1 (by decide) (by decide)).2 rightCross))
    · obtain ⟨yz,pz,u,up,rel,ex,fy⟩ := h
      have anti : Y.val=(fun a=> -(u*C.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      exact Or.inr (Or.inr (history_cover_opposition_with_retained_history_full_span_exact_clock Ra' La nc δ ds Y AX
        (B.A c) C (Classical.choice ((P.cov c).centered P.WL P.frame (B.am c) pz (B.lp c) (B.lm c) (B.lz c)
          (fun u t=>P.iv _ (B.am c u) t))) rmem rinj mem inj (by omega) (B.am c) (B.ai c)
        (fun a b=>Ne.symm (ma b a)) (fun a b=>Ne.symm (cA b a)) (fun a b=>Ne.symm (cM b a))
        B.F B.fm B.fi rf fd (B.fa · c) y yl K0 sp P.WL P.iw P.iv u up yz pz anti (by omega)
        DI DW dy (B.tail_independent c) tw ty dt dc tc (fun a=>(fy a).2)
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun a b=>(dot_comm _ _).trans (et b a))
        (fun b=>(dot_comm _ _).trans (ec b)) EI EW ey xD tx (ex 0 (by decide) (by decide)).2 leftCross))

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
