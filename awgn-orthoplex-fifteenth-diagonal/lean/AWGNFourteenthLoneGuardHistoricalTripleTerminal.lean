import AWGNHistoricalTwoCenteredFineEntryRates
import AWGNFourteenthLoneGuardHistoricalTripleCanonical
import AWGNPhysicalPairedRetuneFromActualRates
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNIndependentTwoBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 33000000 in
theorem FirstMixedGuardFamilyPacketSeven.lone_guard_historical_triple_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j₀ d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I) (Ii : Function.Injective I) (ni : ∀ k,I k≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (guardOr : ∀ u,dot (v (B.D d)) (P.cov (I u)).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ a j,RealConverges (fun t=>Z t (B.F a) j) (y a j))
    (tr : R0.loneGuardThreeMacroCircuit) : OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  obtain ⟨az,bz,yz,⟨a,b,c,ap,bp,cp,eq⟩,ci⟩ := R0.lone_guard_historical_triple_canonical tr
  let good := fun D=>D∈base
  let j := I 0
  let k := I 1
  have jk : j≠k := fun eq=>(by decide : (0:Fin 2)≠1) (Ii eq)
  let p := fun l=>(P.cov l).pk
  let q := (p j).val
  let z := (p k).val
  let A := B.activatesOneSites i d
  let C := B.A j
  let D := B.A k
  let E := B.activatesOneProbes i d
  let Tj := fun a : Fin (B.k j)=>v (C a.succ)
  let Tk := fun a : Fin (B.k k)=>v (D a.succ)
  let Tail := joinVectors Tj Tk
  let QV : Fin ((B.k j+B.k k)+1+1)→Fin (n+7)→R := Fin.cases q (Fin.cases z Tail)
  let Head := joinVectors E QV
  let σ := R0.σ
  have ss := R0.ss
  let ρ := fun t=>H.stage.σ (σ t)
  have rs := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Lρ := fun (u : Nat→R) (a : R) (l : RealConverges u a)=>limit_along_strict_steps u a l ρ rs
  let Lσ := fun (u : Nat→R) (a : R) (l : RealConverges u a)=>limit_along_strict_steps u a l σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.stage.θ (σ t)
  let Cal := fun t=>H.stage.Cal (σ t)
  let g := fun t=>H.stage.g (σ t)
  let U := fun t=>coordinates (fun a=>Zρ t (A a)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (R0.head.p u)) (R0.head.hp t) (U t)
  let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let PC := (p j).rebase ρ rs
  let PD := (p k).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let QD := PD.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let γ := PD.α
  let V := fun t=>coordinates (fun a=>Zρ t (C a)) (β t)
  let X := fun t=>coordinates (fun a=>Zρ t (D a)) (γ t)
  let Vr := fun t=>orthogonalResidual (fun a=>Wρ t (QC.p a)) (QC.hp t) (V t)
  let Xr := fun t=>orthogonalResidual (fun a=>Wρ t (QD.p a)) (QD.hp t) (X t)
  obtain ⟨Rj⟩ := (P.cov j).centered P.WL P.frame (B.am j) (bz 0) (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  obtain ⟨Rk⟩ := (P.cov k).centered P.WL P.frame (B.am k) (bz 1) (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  let u := fun t=>Rj.w (ρ t)
  let w := fun t=>Rk.w (ρ t)
  have uz : RealConverges u 0 := bz 0 ▸ Lρ _ _ Rj.wl
  have wz : RealConverges w 0 := bz 1 ▸ Lρ _ _ Rk.wl
  let r := b/a
  let h := c/a
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have hp : 0<h := (dual_positive_quantities_nonzero _ _ cp ap).2.2.2
  have opp u : R0.x u+r*q u+h*z u=0 := by
    have e := awgn_normalize_quad a b c 0 (R0.x u) (q u) (z u) 0 ap
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using eq u)
    simpa only [r,h,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using e
  have xn : ∃ u,R0.x u≠0 := by
    apply Classical.byContradiction
    intro no
    have z : R0.x=(fun _=>0) := funext (fun u=>Classical.byContradiction (fun h=>no ⟨u,h⟩))
    have m := R0.mass
    rw [az,z] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  obtain ⟨l,xl⟩ := xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t l) g κ (R0.x l) xl
    (fun _=>compact_weight_positive _ _) (Lσ _ _ (H.stage.small l)) (R0.xG l)
  have cRoom i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.stage.cRoom i j
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  let geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let gg := fun l=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have norm D (dg : good D) t : dot (P.W0 t) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) t
  have tmacro l u (a : Fin (B.k l)) : dot (v (B.A l a.succ)) (p u).val=0 := by
    simpa only [Fin.addCases_left] using (gg l).2.1 a (Fin.castAdd f u)
  have tf u a : dot (Tail a) (p u).val=0 := Fin.addCases (motive:=fun a=>dot (Tail a) (p u).val=0)
    (fun a=>by simpa only [Tail,Tj,C,joinVectors,Fin.addCases_left] using tmacro j u a)
    (fun a=>by simpa only [Tail,Tk,D,joinVectors,Fin.addCases_right] using tmacro k u a) a
  have et l (ne : i≠l) a (b : Fin (B.k l)) : dot (E a) (v (B.A l b.succ))=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v (B.A l b.succ))=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
        using B.ao i l ne a.succ b.succ)
      (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right,
        (dot_comm (v (B.D d)))] using B.ed l b.succ d) a
  have em u a : dot (E a) (p (I u)).val=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (p (I u)).val=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
        using tmacro i (I u) a)
      (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right]
        using guardOr u) a
  have ti : CoordinateIndependent Tail := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent j) (B.tail_independent k) (fun a b=>B.ao j k jk a.succ b.succ)
  have qi : CoordinateIndependent QV := independent_two_then_tail q z Tail ci ti
    (fun a=>(dot_comm _ _).trans (tf j a)) (fun a=>(dot_comm _ _).trans (tf k a))
  have QT a b : dot (E a) (Tail b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (Tail b)=0)
    (fun b=>by simpa only [Tail,Tj,C,joinVectors,Fin.addCases_left] using et j (Ne.symm (ni 0)) a b)
    (fun b=>by simpa only [Tail,Tk,D,joinVectors,Fin.addCases_right] using et k (Ne.symm (ni 1)) a b) b
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd qi
    (fun a b=>Fin.cases (motive:=fun b=>dot (E a) (QV b)=0) (em 0 a)
      (Fin.cases (motive:=fun b=>dot (E a) (QV b.succ)=0) (em 1 a) (QT a)) b)
  have HW a b : dot (P.W0 a) (Head b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (Head b)=0)
      (fun b=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW a b)
      (fun b=>by
        simp only [Head,joinVectors,Fin.addCases_right]
        exact Fin.cases (motive:=fun b=>dot (P.W0 a) (QV b)=0) ((p j).Wval a)
          (Fin.cases (motive:=fun b=>dot (P.W0 a) (QV b.succ)=0) ((p k).Wval a)
            (fun b=>Fin.addCases (motive:=fun b=>dot (P.W0 a) (Tail b)=0)
              (fun b=>by simpa only [Tail,Tj,C,joinVectors,Fin.addCases_left] using norm _ (B.am j b.succ) a)
              (fun b=>by simpa only [Tail,Tk,D,joinVectors,Fin.addCases_right] using norm _ (B.am k b.succ) a) b)) b) b
  have apart l (ne : l≠i) a b : B.A l a≠A b := Fin.addCases (motive:=fun b=>B.A l a≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis l i ne a b)
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d l a)) b
  have defAC := nested_fine_macro_deficit_limit U V Pr Vr κ u K R0.x q
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (Rj.wp _))
    (az ▸ R0.wL) uz R0.xL (fun j=>Lρ _ _ (Rj.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A C (B.am j) (apart j (ni 0))
      α β (fun t a=>le_of_lt (PC.ap t a)) PC.am R0.head QC)
  have defAD := nested_fine_macro_deficit_limit U X Pr Xr κ w K R0.x z
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (Rk.wp _))
    (az ▸ R0.wL) wz R0.xL (fun j=>Lρ _ _ (Rk.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A D (B.am k) (apart k (ni 1))
      α γ (fun t a=>le_of_lt (PD.ap t a)) PD.am R0.head QD)
  have defCD := nested_fine_macro_deficit_limit V X Vr Xr u w K q z
    (fun _=>le_of_lt (Rj.wp _)) (fun _=>le_of_lt (Rk.wp _)) uz wz
    (fun a=>Lρ _ _ (Rj.ownMacroL a)) (fun a=>Lρ _ _ (Rk.ownMacroL a))
    (covering_simplex_relative_cross PC PD (B.am k) (B.dis k j (Ne.symm jk)) fr.2.1)
  let cap := P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let capA := fun t a b (ne : a≠b)=>cap (ρ t) (A a) (A b) (H.mem a) (H.mem b) (fun e=>ne (H.inj e))
  let capB l := fun t a b (ne : a≠b)=>cap t (B.A l a) (B.A l b) (B.am l a) (B.am l b) (fun e=>ne (B.ai l e))
  have br l := covered_raw_within_rate (fun t a=>Z t (B.A l a)) (p l).α s (p l).major K K0
    (p l).ap (p l).major0 (p l).majorN (capB l) (p l).majorL
  let AA := fun t a=>Zρ t (A a)
  let BB := fun t a=>Zρ t (C a)
  let CC := fun t a=>Zρ t (D a)
  let RA := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (AA t a)
  let RB := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (BB t a)
  let RC := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (CC t a)
  let IB := fun t a=>compactSiteWeight (fun _ : Fin 1=>BB t a) 0
  let IC := fun t a=>compactSiteWeight (fun _ : Fin 1=>CC t a) 0
  have mA l : RealConverges (fun t=>κ t*coordinates (RA t) (α t) l) (R0.x l) := by
    have Eq t : coordinates (RA t) (α t)=G t := by unfold G U RA AA;rw [weighted_projection_residual_commute]
    simpa only [Eq] using R0.xG l
  obtain ⟨J,θ,tp,tm,rate,probe⟩ := historical_two_centered_fine_entry_rates E RA RB α Cal β IB
    (fun t=>H.stage.tp (σ t)) PC.ap (fun t=>H.stage.tm (σ t)) PC.am κ u
    (fun _=>compact_weight_positive _ _) (fun _=>Rj.wp _) (fun a=>v (C a))
    RC γ IC w (fun _=>Rk.wp _) PD.ap PD.am (fun a=>v (D a))
    R0.x q z r h rp hp (fun j=>Lρ _ _ (Rk.macroL j)) (fun a=>Lρ _ _ (Rk.coarse a))
    (fun a=>Lρ _ _ (Rk.fine a)) (fun a j=>Lρ _ _ (Rk.rawScaledL a j)) opp HI
    g (fun t=>H.stage.gp (σ t)) gap cRoom (fun a j=>Lσ _ _ (H.stage.cL a j))
    (fun a=>Lρ _ _ (Rj.coarse a)) (fun a=>Lρ _ _ (Rj.fine a)) (fun a j=>Lρ _ _ (Rj.rawScaledL a j)) mA
    (fun l=>Lρ _ _ (Rj.macroL l)) AA BB CC sρ K (-(dot R0.x q)) (-(dot R0.x z)) (-(dot q z))
    (fun a=>Lσ _ _ (H.stage.sr a)) (fun a=>Lρ _ _ (Rj.scaleRoom a)) (fun a=>Lρ _ _ (Rk.scaleRoom a))
    capA (fun t=>capB j (ρ t)) (fun t=>capB k (ρ t))
    (fun t a b=>cap _ _ _ (H.mem a) (B.am j b) (Ne.symm (apart j (ni 0) b a)))
    (fun t a b=>cap _ _ _ (H.mem a) (B.am k b) (Ne.symm (apart k (ni 1) b a)))
    (fun t a b=>cap _ _ _ (B.am j a) (B.am k b) (B.dis j k jk a b))
    (fun a b=>Lσ _ _ (H.stage.rate a b)) (fun a b=>Lρ _ _ (br j a b)) (fun a b=>Lρ _ _ (br k a b))
    defAC defAD defCD
  let M := entryJoin3 A C D
  have mg u : good (M u) := Fin.addCases (motive:=fun u=>good (M u))
    (Fin.addCases (m:=(B.k i+1)+1) (n:=B.k j+1) (motive:=fun u=>good (M (Fin.castAdd (B.k k+1) u)))
      (fun a=>by simpa only [M,entryJoin3_left] using H.mem a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.am j a))
    (fun a=>by simpa only [M,entryJoin3_right] using B.am k a) u
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint _ _ H.inj (B.ai j)
    (fun a b=>Ne.symm (apart j (ni 0) b a))) (B.ai k)
    (fun a b=>Fin.addCases (motive:=fun a=>Fin.addCases A C a≠D b)
      (fun a=>by simpa only [Fin.addCases_left] using Ne.symm (apart k (ni 1) b a))
      (fun a=>by simpa only [Fin.addCases_right] using B.dis j k jk a b) a)
  have mf l u : B.F l≠M u := Fin.addCases (motive:=fun u=>B.F l≠M u)
    (Fin.addCases (m:=(B.k i+1)+1) (n:=B.k j+1) (motive:=fun u=>B.F l≠M (Fin.castAdd (B.k k+1) u))
      (fun a=>by simpa only [M,entryJoin3_left] using H.fdis l a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.fa l j a))
    (fun a=>by simpa only [M,entryJoin3_right] using B.fa l k a) u
  let τ := fun t=>ρ (t+J)
  have ts := strict_steps_compose_sequences ρ (fun t=>t+J) rs (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  let Lτ := fun (u : Nat→R) (a : R) (l : RealConverges u a)=>limit_along_strict_steps u a l τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  have zL a j : RealConverges (fun t=>Z (τ t) (B.F a) j) (y a j) := Lτ _ _ (yl a j)
  have QY a u : dot (QV a) (y u)=0 :=
    Fin.cases (motive:=fun a=>dot (QV a) (y u)=0) (yz 0 u)
      (Fin.cases (motive:=fun a=>dot (QV a.succ) (y u)=0) (yz 1 u)
        (fun a=>Fin.addCases (motive:=fun a=>dot (Tail a) (y u)=0)
          (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_left,Tj,C,Fin.addCases_right] using (gg j).2.1 a (Fin.natAdd B.q u))
          (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_right,Tk,D] using (gg k).2.1 a (Fin.natAdd B.q u)) a)) a
  have HY a u : dot (Head a) (y u)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y u)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left,E] using H.pY a u)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using QY a u) a
  have atM t : (fun u=>Z (τ t) (M u))=entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) := by
    funext u
    refine Fin.addCases (motive:=fun a=>Z (τ t) (M a)=entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) a) ?_ ?_ u
    · intro u
      refine Fin.addCases (m:=(B.k i+1)+1) (n:=B.k j+1) (motive:=fun u=>Z (τ t) (M (Fin.castAdd (B.k k+1) u))=
        entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) (Fin.castAdd (B.k k+1) u)) ?_ ?_ u
      · intro a;simp only [M,entryJoin3_left,τ,AA,Zρ]
      · intro a;simp only [M,entryJoin3_middle,τ,BB,Zρ]
    · intro a;simp only [M,entryJoin3_right,τ,CC,Zρ]
  have rate' a b : RealConverges (fun t=>s (τ t)*s (τ t)*zeroSelfDeficit (fun u=>Z (τ t) (M u)) K a b*θ t b/θ t a) 0 := by
    simpa only [atM,τ,sρ] using rate a b
  have pr' t a : dot (Head a) (orthogonalResidual (P.W (τ t)) (frτ.2.2.2.2.2.2.2.1 t)
      (coordinates (fun u=>Z (τ t) (M u)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute]
    have e : (fun u=>orthogonalResidual (P.W (τ t)) (frτ.2.2.2.2.2.2.2.1 t)
        (entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) u))=
        entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J)) := by
      funext u
      refine Fin.addCases (motive:=fun a=>orthogonalResidual (P.W (τ t)) (frτ.2.2.2.2.2.2.2.1 t)
        (entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) a)=entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J)) a) ?_ ?_ u
      · intro u
        refine Fin.addCases (m:=(B.k i+1)+1) (n:=B.k j+1) (motive:=fun u=>orthogonalResidual (P.W (τ t)) (frτ.2.2.2.2.2.2.2.1 t)
          (entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J)) (Fin.castAdd (B.k k+1) u))=
          entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J)) (Fin.castAdd (B.k k+1) u)) ?_ ?_ u
        · intro a;simp only [entryJoin3_left,RA,τ,Wρ]
        · intro a;simp only [entryJoin3_middle,RB,τ,Wρ]
      · intro a;simp only [entryJoin3_right,RC,τ,Wρ]
    have e' : (fun u=>orthogonalResidual (P.W (τ t)) (frτ.2.2.2.2.2.2.2.1 t) (Z (τ t) (M u)))=
        entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J)) := by
      funext u
      rw [congrFun (atM t) u]
      exact congrFun e u
    rw [e']
    exact probe t a
  have dim : (B.k i+1+((B.k j+B.k k)+1+1))+1=7 := by dsimp [j,k];omega
  have terminal := prepared_single_merge_no_guards_terminalSevenResidual (d:=1) frτ ω v B.F y
    M (by omega) mg mi B.fm mf zL Head HI HW HY
    dim (fun a j=>Lτ _ _ (P.WL a j)) (fun t=>sp (τ t))
    (fun D h=>Lτ _ _ (P.iw D h)) (fun D h j=>Lτ _ _ (P.iv D h j)) θ tp tm rate' pr'
  rcases terminal with out|⟨δ,ds,score⟩
  · obtain ⟨out⟩ := out
    exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,
      (by simpa only [show (1+f)-1=f by omega] using out.score)⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,
    (by simpa only [show (1+f)-1=f by omega] using score)⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
