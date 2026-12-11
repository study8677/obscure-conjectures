import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthSecondaryOldPairFinishSevenResidual
import AWGNTwoPreparedCompactDimTargets
import AWGNTwoHistoryCompactAlignment
import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNTwoPreparedCompactDimTargets
import AWGNPositiveNonacuteTripleBasis
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 27000000 in
theorem historical_compact_orthogonal_opposed_guardSevenResidual {m n f h a k : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (A : Fin a→CentroidBlock m) (E : Fin k→Fin (n+7)→R)
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (j : Fin B.q) (l : Fin B.b) (jdis : ∀ a b,B.A j a≠A b) (ldis : ∀ a,B.D l≠A a)
    (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (rel : ∀ u,(P.cov j).pk.val u+r*v (B.D l) u=0)
    (sp : ∀ t,0<s t) :
    ∀ b,dot (B.activatesOneProbes j l b) X.val=0 := by
  let ρ := fun t=>L.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.σ σ L.ss ss
  let W' := fun t=>P.W (ρ t)
  let Z' := fun t=>Z (ρ t)
  let s' := fun t=>s (ρ t)
  let pc := (P.cov j).pk.rebase ρ rs
  let qc := pc.asPrepared (fun t=>sp (ρ t))
  let α := fun t=>L.θ (σ t)
  let β := pc.α
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z' t (B.A j i)) (β t)
  let Pr := fun t=>orthogonalResidual (fun i=>W' t (X.block.p i)) (X.block.hp t) (U t)
  let Qr := fun t=>orthogonalResidual (fun i=>W' t (qc.p i)) (qc.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
  let q := (P.cov j).pk.val
  let e := v (B.D l)
  have xe : dot e X.val≤0 := X.polar _ (B.dm l) ldis (B.dz l)
  have xq : dot X.val q≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr Qr w u K X.weight 0 X.val q
      (two_prepared_blocks_relative_score W' Z' P.o (fun D=>D∈base) s' (fun t=>sp (ρ t)) K P.S A (B.A j)
        (B.am j) jdis α β (fun t i=>le_of_lt (pc.ap t i)) pc.am X.block qc)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      X.limW (jz ▸ pc.weightL) (by rw [AwgnFieldToolkit.mul_zero]) X.limV pc.valL
  have ge : dot e X.val=0 := by
    have E : q=(fun u=>(-r)*e u) := by funext u;have H:=rel u;grind only
    rw [E,dot_scale_right_real,dot_comm X.val] at xq
    have H : r*(-dot e X.val)≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot e X.val)=(-r)*dot e X.val from by grind only]
    have T := positive_scale_le_cancel rp H
    grind only
  have tail b : dot (v (B.A j b)) X.val=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>v (B.A j i)) (B.l j) (B.lp j) (B.lz j) X.val
      (fun i=>X.polar _ (B.am j i) (jdis i) (B.az j i)) b
  intro b
  exact Fin.addCases (motive:=fun b=>dot (B.activatesOneProbes j l b) X.val=0)
    (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using tail a.succ)
    (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using ge) b

set_option maxHeartbeats 76000000 in
theorem LowOneGuardInitialActivationSevenResidual.disjoint_activation_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} (hq : B.q=2) (hb : B.b=2) (small : h≤6)
    {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (ij : i≠j) (dl : d≠l)
    (r c : R) (rp : 0<r) (cp : 0<c) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (relA : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0)
    (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+h-7)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  obtain ⟨J,_,_,_,_,disjoint,probeOr⟩ := H.align_second_disjoint_guard l ij dl c cp jz relB K0 sp yl
  let L := H.stage.alongSevenResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSevenResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesOneSites i d
  let C := B.activatesOneSites j l
  let E := B.activatesOneProbes i d
  let F := B.activatesOneProbes j l
  let ρ := fun t=>L.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.σ σ L.ss ss
  let ta := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
  let tb := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h σ ss
  let W' := fun t=>P.W (ρ t)
  let Z' := fun t=>Z (ρ t)
  let s' := fun t=>s (ρ t)
  let good := fun D=>D∈base
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>L.θ (σ t)
  let β := fun t=>R'.θ (σ t)
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z' t (C i)) (β t)
  let Pr := fun t=>orthogonalResidual (fun i=>W' t (X.block.p i)) (X.block.hp t) (U t)
  let Qr := fun t=>orthogonalResidual (fun i=>W' t (Y.block.p i)) (Y.block.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
  let EF := joinVectors E F
  let Head := joinVectors P.W0 EF
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Ne.symm (disjoint b a)
  have cm a : C a∈base := J.mem a
  have fi' b a : B.F b≠C a := J.fdis b a
  have gl a : B.D l≠A a := by
    have D0 : C (Fin.natAdd (B.k j+1) (0:Fin 1))=B.D l := by
      simp only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right]
    exact D0 ▸ dis _ a
  have gd a : B.D d≠C a := by
    have D0 : A (Fin.natAdd (B.k i+1) (0:Fin 1))=B.D d := by
      simp only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right]
    exact D0 ▸ disjoint _ a
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guardSevenResidual B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,FourteenthVariableSimplexFrameSevenResidual.rebase] using J.pW u a) a
  have efy a b : dot (EF a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (EF a) (y b)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pY a b) a
  have efx a : dot (EF a) x=0 := Fin.addCases (motive:=fun a=>dot (EF a) x=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using xd a) a
  have efq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using yd a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 efI efW
  have hn (z : Fin (n+7)→R) (Wn : ∀ a,dot (P.W0 a) z=0) (En : ∀ a,dot (EF a) z=0) a : dot (Head a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Head a) z=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using Wn a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using En a) a
  have hy a b : dot (Head a) (y b)=0 := hn _ (fun u=>geo.2.2 _ (B.fm b) _ (yl b) u) (fun a=>efy a b) a
  have hx a : dot (Head a) x=0 := hn _ X.orthW efx a
  have hq' a : dot (Head a) q=0 := hn _ Y.orthW efq a
  have census := B.last_two_guard_census hq hb small
  have ki := census.2.2.2 i
  have kj := census.2.2.2 j
  have dim : (n+((B.k i+1)+(B.k j+1)))+3=n+7 := by omega
  have key : f-1=f+h-7 := by have hh:=census.1;omega
  let cap := P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have line := two_prepared_compact_dim_targets dim Head HI W' Z' P.o good s' K P.S
    (fun t=>sp (ρ t)) A C B.F cm B.fm dis H.fdis fi' α β (fun t i=>le_of_lt (R'.tp (σ t) i)) (fun t=>R'.tm (σ t))
    X.block Y.block x q y X.weight Y.weight hx hq' hy X.mass Y.mass
    (fun t i j ne=>cap _ _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    X.limW Y.limW X.limV Y.limV (fun i j=>ta _ _ (yl i j))
  rcases line with term|⟨xz,qz,no⟩
  · have te : 2+f-3=f+h-7 := by omega
    exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,cm,dis,H.fdis,fi',α,β,
      (fun t i=>le_of_lt (L.tp (σ t) i)),(fun t i=>le_of_lt (R'.tp (σ t) i)),
      (fun t=>L.tm (σ t)),(fun t=>R'.tm (σ t)),(by simpa only [te] using term)⟩⟩
  · have xn (a : Fin (n+7)→R) (Ω : R) (mass : Ω+coordSize a=1) (z : Ω=0) : ∃ i,a i≠0 := by
      apply Classical.byContradiction
      intro no
      have E : a=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
      rw [E,z] at mass
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
      grind only
    have xne := xn x X.weight X.mass xz
    have qne := xn q Y.weight Y.mass qz
    let rr := two_prepared_blocks_relative_score W' Z' P.o good s' (fun t=>sp (ρ t)) K P.S A C cm dis
      α β (fun t i=>le_of_lt (R'.tp (σ t) i)) (fun t=>R'.tm (σ t)) X.block Y.block
    have wx0 : RealConverges w 0 := xz ▸ X.limW
    have uq0 : RealConverges u 0 := qz ▸ Y.limW
    have xq := normalized_relative_pair_score_nonpositive _ Pr Qr w u K 0 0 x q rr
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wx0 uq0 (by rw [AwgnFieldToolkit.zero_mul]) X.limV Y.limV
    obtain ⟨d,dp,anti⟩ := dependent_nonzero_nonacute_pair_opposed x q xne qne xq no
    have qY b : dot q (y b)=0 := by
      have xp := normalized_relative_pair_score_nonpositive _ Pr (fun t=>Z' t (B.F b)) w (fun _=>1) K 0 1 x (y b)
        (X.block.external_relative _ (B.fm b) (H.fdis b)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
        wx0 (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) X.limV
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using ta _ _ (yl b j))
      have qp := normalized_relative_pair_score_nonpositive _ Qr (fun t=>Z' t (B.F b)) u (fun _=>1) K 0 1 q (y b)
        (Y.block.external_relative _ (B.fm b) (fi' b)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
        uq0 (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) Y.limV
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using ta _ _ (yl b j))
      have xeq : x=(fun j=>(-d)*q j) := by funext j;have H:=anti j;grind only
      rw [xeq,dot_scale_left_real] at xp
      have T : d*(-dot q (y b))≤d*0 := by
        rwa [AwgnFieldToolkit.mul_zero,show d*(-dot q (y b))=(-d)*dot q (y b) from by grind only]
      have A := positive_scale_le_cancel dp T
      grind only
    have qs : 0<dot q q := by
      have g := AwgnFieldProjection.dot_self_nonneg q
      obtain ⟨a,na⟩ := qne
      apply Classical.byContradiction
      intro bad
      exact na (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
    let AllN : Fin (((B.k i+1)+(B.k j+1))+1)→Fin (n+7)→R := Fin.cases q EF
    have AllI : CoordinateIndependent AllN := independent_orthogonal_cons q EF qs efI (fun a=>by rw [dot_comm];exact efq a)
    have AllW a b : dot (P.W0 a) (AllN b)=0 :=
      Fin.cases (motive:=fun b=>dot (P.W0 a) (AllN b)=0) (Y.orthW a) (efW a) b
    have AllY a b : dot (AllN a) (y b)=0 :=
      Fin.cases (motive:=fun a=>dot (AllN a) (y b)=0) (qY b) (fun a=>efy a b) a
    let M := Fin.addCases (motive:=fun _=>CentroidBlock m) A C
    have Mm a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
      (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
      (fun a=>by simpa only [M,Fin.addCases_right] using cm a) a
    have Mi : Function.Injective M := fin_join_injective_disjoint A C H.inj J.inj disjoint
    have Md b a : B.F b≠M a := Fin.addCases (motive:=fun a=>B.F b≠M a)
      (fun a=>by simpa only [M,Fin.addCases_left] using H.fdis b a)
      (fun a=>by simpa only [M,Fin.addCases_right] using fi' b a) a
    let g := fun t=>L.g (σ t)
    let z := fun t=>R'.g (σ t)
    let G1 := fun t=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 t) (U t)
    let G2 := fun t=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 t) (V t)
    obtain ⟨ax,axx⟩ := xne
    obtain ⟨aq,aqq⟩ := qne
    have gapA := vanishing_to_nonzero_scale_ratio (fun t=>G1 t ax) g w (x ax) axx
      (fun _=>compact_weight_positive _ _) (tb _ _ (L.small ax)) (X.global ax)
    have gapB := vanishing_to_nonzero_scale_ratio (fun t=>G2 t aq) z u (q aq) aqq
      (fun _=>compact_weight_positive _ _) (tb _ _ (R'.small aq)) (Y.global aq)
    have crA i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (L.Cal (σ t) i j/(g t*α t j))≤C := by
      obtain ⟨C,C0,N,CL⟩ := L.cRoom i j
      exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    have crB i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (R'.Cal (σ t) i j/(z t*β t j))≤C := by
      obtain ⟨C,C0,N,CL⟩ := R'.cRoom i j
      exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    have df := nested_fine_macro_deficit_limit U V Pr Qr w u K x q
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wx0 uq0 X.limV Y.limV rr
    have anti' j : x j= -(d*q j) := by have H:=anti j;grind only
    have globalB j : RealConverges (fun t=>u t*coordinates
        (fun a=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 t) (Z' t (C a))) (β t) j) (q j) := by
      have eq t : coordinates (fun a=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 t) (Z' t (C a))) (β t)=G2 t := by
        unfold G2 V
        rw [weighted_projection_residual_commute]
      simp only [eq]
      exact Y.global j
    obtain ⟨J0,θ,θp,θm,θr,θe⟩ := multistage_double_history_retune_from_actual_rates W' E F q AllI
      Z' P.o good A C 0 Mm Mi s' w g u z K P.H P.Q P.S P.G fr
      (fun t=>L.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
      (fun t=>R'.gp (σ t)) gapA gapB α (fun t=>L.Cal (σ t)) β (fun t=>R'.Cal (σ t))
      (fun t=>L.tp (σ t)) (fun t=>L.tm (σ t)) (fun t=>R'.tp (σ t)) (fun t=>R'.tm (σ t))
      crA crB d (-(dot x q)) dp (fun i j=>tb _ _ (L.cL i j)) globalB (fun i j=>tb _ _ (R'.cL i j))
      (fun j=>by rw [←anti' j];exact X.global j) df
      (fun a=>tb _ _ (L.sr a)) (fun a=>tb _ _ (R'.sr a))
      (fun a b=>tb _ _ (L.rate a b)) (fun a b=>tb _ _ (R'.rate a b))
    let η t := t+J0
    have et : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J0
    let τ t := ρ (η t)
    have ts := strict_steps_compose_sequences ρ η rs et
    let TT := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h τ ts
    let fr' := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
    have dim' : (((B.k i+1)+(B.k j+1))+1)+2=7 := by omega
    have out := prepared_single_merge_no_guards_terminalSevenResidual fr' ω v B.F y M (by omega) Mm Mi B.fm Md
      (fun i j=>TT _ _ (yl i j)) AllN AllI AllW AllY dim' (fun i j=>TT _ _ (P.WL i j)) (fun t=>sp (τ t))
      (fun D h=>TT _ _ (P.iw D h)) (fun D h j=>TT _ _ (P.iv D h j)) θ θp θm θr θe
    have eq : (1+f)-2=f+h-7 := by have hh:=census.1;omega
    rw [eq] at out
    rcases out with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
    · exact Or.inr (Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
        out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩)
    · exact Or.inr (Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,score⟩)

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
