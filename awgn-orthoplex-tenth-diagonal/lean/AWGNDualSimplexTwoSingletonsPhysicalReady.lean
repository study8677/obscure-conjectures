import AWGNDualSimplexTwoSingletonsConvexBalance
import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem dual_simplex_two_singletons_physical_ready {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (D E0 : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (eg : good E0)
    (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (ea : ∀ i,E0≠A i) (eb : ∀ i,E0≠B i) (de : D≠E0)
    (v : CentroidBlock m→Fin d→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G frame v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G frame v pb)
    (az : pa.weight=0) (bz : pb.weight=0)
    (c e f : R) (cp : 0<c) (ep : 0<e) (fp : 0<f)
    (anti : ∀ j,pa.val j+c*pb.val j+e*v D j+f*v E0 j=0) :
    let E : Fin ((((a+b)+1)+1)+1)→Fin d→R := Fin.cases pb.val
      (Fin.cases (v D) (Fin.cases (v E0) (Fin.addCases (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ)))))
    CoordinateIndependent E →
    let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    RealConverges inv 0 →
    (∀ j,RealConverges (fun t=>inv t*Z t D j) (v D j)) →
    let invE := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t E0) 0
    RealConverges invE 0 →
    (∀ j,RealConverges (fun t=>invE t*Z t E0 j) (v E0 j)) →
    let sites := entryJoin3 A B (Fin.addCases (m:=1) (n:=1) (motive:=fun _=>CentroidBlock m) (fun _ : Fin 1=>D) (fun _ : Fin 1=>E0))
    ∃ J : Nat,∃ γ : Nat→Fin (((a+1)+(b+1))+2)→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*
        γ t j/γ t i) 0) ∧
      ∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (γ t)))=0 := by
  intro E EI inv iL diL invE eL eiL sites
  let Z_A := fun t i=>Z t (A i)
  let Z_B := fun t i=>Z t (B i)
  let Z_D := fun t (_ : Fin 1)=>Z t D
  let Z_E := fun t (_ : Fin 1)=>Z t E0
  let IA := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_A t i) 0
  let IB := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_B t i) 0
  let hw := frame.2.2.2.2.2.2.2.1
  let A₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_A t i)
  let B₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_B t i)
  let Y := fun t=>orthogonalResidual (W t) (hw t) (Z t D)
  let YY := fun t=>orthogonalResidual (W t) (hw t) (Z t E0)
  let α := pa.α
  let β := pb.α
  let w := RA.w
  let u := RB.w
  let P_A := fun t=>orthogonalResidual (fun j=>W t (pa.p j)) (pa.h t) (coordinates (Z_A t) (α t))
  let P_B := fun t=>orthogonalResidual (fun j=>W t (pb.p j)) (pb.h t) (coordinates (Z_B t) (β t))
  have ip t : 0<inv t := compact_weight_positive _ _
  have YL := (physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame pa.p id
    (fun i j h=>h) (fun i=>⟨pa.p i,rfl⟩) pa.h hw (fun t=>coordinates (Z_A t) (α t)) w pa.val pa.Wval
    RA.ownMacroL).2 D dg (v D) diL
  have EL := (physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame pa.p id
    (fun i j h=>h) (fun i=>⟨pa.p i,rfl⟩) pa.h hw (fun t=>coordinates (Z_A t) (α t)) w pa.val pa.Wval
    RA.ownMacroL).2 E0 eg (v E0) eiL
  have eip t : 0<invE t := compact_weight_positive _ _
  obtain ⟨J,θ,χ,lam,mu,nu,xi,shares,rAB,rAD,rAE,ms,boxA,boxB,probe⟩ :=
    dual_simplex_two_singletons_convex_balance A₂ B₂ α IA β IB pa.ap pb.ap pa.am pb.am
      w u RA.wp RB.wp (fun i=>v (A i)) (fun i=>v (B i)) Y YY inv invE ip eip pa.val pb.val (v D) (v E0) c e f cp ep fp YL EL anti EI
      RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let S := fun t=>s (t+J)
  let WL' := fun (Y : Nat→R) (h : R) (L : RealConverges Y h)=>convergence_after_common_tail Y h L J
  let AZ := fun t=>Z_A (t+J)
  let BZ := fun t=>Z_B (t+J)
  let DZ := fun t=>Z_D (t+J)
  let EZ := fun t=>Z_E (t+J)
  let az' := fun t=>α (t+J)
  let bz' := fun t=>β (t+J)
  let one : Nat→Fin 1→R := fun _ _=>1
  let dwt : Nat→Fin 1→R := fun t _=>nu t
  let ewt : Nat→Fin 1→R := fun t _=>xi t
  let LE := fun t=>centroidRawProfile (Z t E0)
  let LD := fun t=>centroidRawProfile (Z t D)
  have oneM t : finSum (one t)=1 := by
    simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have single (Y0 : Fin d→R) : coordinates (fun _ : Fin 1=>Y0) (fun _=>1)=Y0 := by
    funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
  have cap := frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have relAB := covering_simplex_relative_cross pa pb bg ba frame.2.1
  have relAD := covering_simplex_external_relative pa D dg da
  have relBD := covering_simplex_external_relative pb D dg db
  have relAE := covering_simplex_external_relative pa E0 eg ea
  have relBE := covering_simplex_external_relative pb E0 eg eb
  have w0 : RealConverges w 0 := by simpa only [az] using RA.wl
  have u0 : RealConverges u 0 := by simpa only [bz] using RB.wl
  have dAB := nested_fine_macro_deficit_limit _ _ P_A P_B w u K pa.val pb.val
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (RB.wp t)) w0 u0 RA.ownMacroL RB.ownMacroL relAB
  have dAD := nested_fine_macro_deficit_limit _ _ P_A (fun t=>Z t D) w inv K pa.val (v D)
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (ip t)) w0 iL RA.ownMacroL diL relAD
  have dBD := nested_fine_macro_deficit_limit _ _ P_B (fun t=>Z t D) u inv K pb.val (v D)
    (fun t=>le_of_lt (RB.wp t)) (fun t=>le_of_lt (ip t)) u0 iL RB.ownMacroL diL relBD
  have dAE := nested_fine_macro_deficit_limit _ _ P_A (fun t=>Z t E0) w invE K pa.val (v E0)
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (eip t)) w0 eL RA.ownMacroL eiL relAE
  have dBE := nested_fine_macro_deficit_limit _ _ P_B (fun t=>Z t E0) u invE K pb.val (v E0)
    (fun t=>le_of_lt (RB.wp t)) (fun t=>le_of_lt (eip t)) u0 eL RB.ownMacroL eiL relBE
  have dDE := nested_fine_macro_deficit_limit (fun t=>Z t D) (fun t=>Z t E0) (fun t=>Z t D) (fun t=>Z t E0)
    inv invE K (v D) (v E0) (fun t=>le_of_lt (ip t)) (fun t=>le_of_lt (eip t)) iL eL diL eiL
    ⟨(fun t=>cap t _ _ dg eg de),(fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
      limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  have capA t i j (ne : i≠j) := cap t _ _ (ag i) (ag j) (fun h=>ne (ai h))
  have capB t i j (ne : i≠j) := cap t _ _ (bg i) (bg j) (fun h=>ne (bi h))
  have capD t (i j : Fin 1) (ne : i≠j) : dot (Z_D t i) (Z_D t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have singleWeight t : inv t*LD t=1 := compact_weight_profile_mass _ _
  have invRoom : RealConverges (fun t=>s t/inv t) 0 := by
    have E t : s t/inv t=s t*LD t := by
      have C := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show inv t≠0 by have H:=ip t;grind only)
      have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show inv t≠0 by have H:=ip t;grind only)
      have X := singleWeight t
      grind only
    simpa only [E] using frame.1 _ dg
  have LD0 t : 0≤LD t := by
    have H : 1≤LD t := site_profile_ge_one (fun _ : Fin 1=>Z t D) 0
    grind only
  have dMajor t i : centroidRawProfile (DZ t i)≤LD (t+J)*one t i := by
    have eq : centroidRawProfile (DZ t i)=LD (t+J)*one t i := by
      change LD (t+J)=LD (t+J)*1
      grind only
    rw [eq]
    exact AwgnFieldToolkit.le_refl
  have dShrink : RealConverges (fun t=>S t*S t*LD (t+J)*finSum
      (fun j=>one t j*centroidRawProfile (DZ t j))) 0 := by
    have Y := WL' _ _ (frame.1 _ dg)
    have H := limit_mul _ _ _ _ Y Y
    have Eq t : S t*S t*LD (t+J)*finSum (fun j=>one t j*centroidRawProfile (DZ t j))=
         (s (t+J)*LD (t+J))*(s (t+J)*LD (t+J)) := by
      simp only [one,DZ,Z_D,S,LD,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using H
  have dRoom i : RealConverges (fun t=>S t/(inv (t+J)*one t i)) 0 := by
    simpa only [S,one,Lean.Grind.Semiring.mul_one] using WL' _ _ invRoom
  have dpos t i : 0<dwt t i := (shares t).2.2.1
  have b1 t i : nu t*one t i≤2*dwt t i ∧ dwt t i≤2*(nu t*one t i) := by
    have P := dpos t i
    change nu t*1≤2*nu t ∧ nu t≤2*(nu t*1)
    grind only
  have capE t (i j : Fin 1) (ne : i≠j) : dot (Z_E t i) (Z_E t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have singleWeight t : invE t*LE t=1 := compact_weight_profile_mass _ _
  have eInvRoom : RealConverges (fun t=>s t/invE t) 0 := by
    have E t : s t/invE t=s t*LE t := by
      have C := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show invE t≠0 by have H:=eip t;grind only)
      have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show invE t≠0 by have H:=eip t;grind only)
      have X := singleWeight t
      grind only
    simpa only [E] using frame.1 _ eg
  have LE0 t : 0≤LE t := by
    have H : 1≤LE t := site_profile_ge_one (fun _ : Fin 1=>Z t E0) 0
    grind only
  have eMajor t i : centroidRawProfile (EZ t i)≤LE (t+J)*one t i := by
    have eq : centroidRawProfile (EZ t i)=LE (t+J)*one t i := by
      change LE (t+J)=LE (t+J)*1
      grind only
    rw [eq]
    exact AwgnFieldToolkit.le_refl
  have eShrink : RealConverges (fun t=>S t*S t*LE (t+J)*finSum
      (fun j=>one t j*centroidRawProfile (EZ t j))) 0 := by
    have Y := WL' _ _ (frame.1 _ eg)
    have H := limit_mul _ _ _ _ Y Y
    have Eq t : S t*S t*LE (t+J)*finSum (fun j=>one t j*centroidRawProfile (EZ t j))=
         (s (t+J)*LE (t+J))*(s (t+J)*LE (t+J)) := by
      simp only [one,EZ,Z_E,S,LE,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using H
  have eRoom i : RealConverges (fun t=>S t/(invE (t+J)*one t i)) 0 := by
    simpa only [S,one,Lean.Grind.Semiring.mul_one] using WL' _ _ eInvRoom
  have epos t i : 0<ewt t i := (shares t).2.2.2.1
  have b2 t i : xi t*one t i≤2*ewt t i ∧ ewt t i≤2*(xi t*one t i) := by
    have P := epos t i
    change xi t*1≤2*xi t ∧ xi t≤2*(xi t*1)
    grind only
  have rBD := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>inv (t+J))
    lam mu nu (fun t=>RA.wp _) (fun t=>RB.wp _) (fun t=>ip _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    c e cp rAB rAD
  have rBE := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>invE (t+J))
    lam mu xi (fun t=>RA.wp _) (fun t=>RB.wp _) (fun t=>eip _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    c f cp rAB rAE
  have rDE := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>inv (t+J)) (fun t=>invE (t+J))
    lam nu xi (fun t=>RA.wp _) (fun t=>ip _) (fun t=>eip _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    e f ep rAD rAE
  have cBE := (dual_positive_quantities_nonzero _ _ fp cp).2.2.2
  have cDE := (dual_positive_quantities_nonzero _ _ fp ep).2.2.2
  have cBD := (dual_positive_quantities_nonzero _ _ ep cp).2.2.2
  have abR := balanced_pair_merge_entry_rates AZ BZ az' θ bz' χ S (fun t=>w (t+J)) (fun t=>u (t+J)) lam mu
    (fun t=>pa.major (t+J)) (fun t=>pb.major (t+J)) K c (-(dot pa.val pb.val)) K0 cp
    (fun _=>RA.wp _) (fun _=>RB.wp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    (fun _=>pa.ap _) (fun _=>pb.ap _) (fun t i=>(boxA t i).1) (fun t i=>(boxB t i).1)
    (fun _=>pa.am _) (fun _=>pb.am _) (fun t i=>(boxA t i).2) (fun t i=>(boxB t i).2)
    (fun _=>pa.major0 _) (fun _=>pb.major0 _) (fun _=>pa.majorN _) (fun _=>pb.majorN _)
    (fun _=>capA _) (fun _=>capB _) (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (WL' _ _ pa.majorL) (WL' _ _ pb.majorL) (fun i=>WL' _ _ (RA.scaleRoom i)) (fun i=>WL' _ _ (RB.scaleRoom i))
    rAB (WL' _ _ dAB)
  have adR := balanced_pair_merge_entry_rates AZ DZ az' θ one dwt S (fun t=>w (t+J)) (fun t=>inv (t+J)) lam nu
    (fun t=>pa.major (t+J)) (fun t=>LD (t+J)) K e (-(dot pa.val (v D))) K0 ep
    (fun _=>RA.wp _) (fun _=>ip _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    (fun _=>pa.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxA t i).1) dpos
    (fun _=>pa.am _) oneM (fun t i=>(boxA t i).2) b1
    (fun _=>pa.major0 _) (fun _=>LD0 _) (fun _=>pa.majorN _) dMajor
    (fun _=>capA _) (fun _=>capD _) (fun t i _=>cap _ _ _ (ag i) dg (Ne.symm (da i)))
    (WL' _ _ pa.majorL) dShrink (fun i=>WL' _ _ (RA.scaleRoom i)) dRoom rAD
    (by simpa only [DZ,Z_D,one,single,id,AZ,Z_A,az',α] using WL' _ _ dAD)
  have bdR := balanced_pair_merge_entry_rates BZ DZ bz' χ one dwt S (fun t=>u (t+J)) (fun t=>inv (t+J)) mu nu
    (fun t=>pb.major (t+J)) (fun t=>LD (t+J)) K (e/c) (-(dot pb.val (v D))) K0 cBD
    (fun _=>RB.wp _) (fun _=>ip _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.1)
    (fun _=>pb.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxB t i).1) dpos
    (fun _=>pb.am _) oneM (fun t i=>(boxB t i).2) b1
    (fun _=>pb.major0 _) (fun _=>LD0 _) (fun _=>pb.majorN _) dMajor
    (fun _=>capB _) (fun _=>capD _) (fun t i _=>cap _ _ _ (bg i) dg (Ne.symm (db i)))
    (WL' _ _ pb.majorL) dShrink (fun i=>WL' _ _ (RB.scaleRoom i)) dRoom rBD
    (by simpa only [DZ,Z_D,one,single,id,BZ,Z_B,bz',β] using WL' _ _ dBD)
  have aeR := balanced_pair_merge_entry_rates AZ EZ az' θ one ewt S (fun t=>w (t+J)) (fun t=>invE (t+J)) lam xi
    (fun t=>pa.major (t+J)) (fun t=>LE (t+J)) K f (-(dot pa.val (v E0))) K0 fp
    (fun _=>RA.wp _) (fun _=>eip _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.2.1)
    (fun _=>pa.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxA t i).1) epos
    (fun _=>pa.am _) oneM (fun t i=>(boxA t i).2) b2
    (fun _=>pa.major0 _) (fun _=>LE0 _) (fun _=>pa.majorN _) eMajor
    (fun _=>capA _) (fun _=>capE _) (fun t i _=>cap _ _ _ (ag i) eg (Ne.symm (ea i)))
    (WL' _ _ pa.majorL) eShrink (fun i=>WL' _ _ (RA.scaleRoom i)) eRoom rAE
    (by simpa only [EZ,Z_E,one,single,id,AZ,Z_A,az',α] using WL' _ _ dAE)
  have beR := balanced_pair_merge_entry_rates BZ EZ bz' χ one ewt S (fun t=>u (t+J)) (fun t=>invE (t+J)) mu xi
    (fun t=>pb.major (t+J)) (fun t=>LE (t+J)) K (f/c) (-(dot pb.val (v E0))) K0 cBE
    (fun _=>RB.wp _) (fun _=>eip _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.2.1)
    (fun _=>pb.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxB t i).1) epos
    (fun _=>pb.am _) oneM (fun t i=>(boxB t i).2) b2
    (fun _=>pb.major0 _) (fun _=>LE0 _) (fun _=>pb.majorN _) eMajor
    (fun _=>capB _) (fun _=>capE _) (fun t i _=>cap _ _ _ (bg i) eg (Ne.symm (eb i)))
    (WL' _ _ pb.majorL) eShrink (fun i=>WL' _ _ (RB.scaleRoom i)) eRoom rBE
    (by simpa only [EZ,Z_E,one,single,id,BZ,Z_B,bz',β] using WL' _ _ dBE)
  have deR := balanced_pair_merge_entry_rates DZ EZ one dwt one ewt S (fun t=>inv (t+J)) (fun t=>invE (t+J)) nu xi
    (fun t=>LD (t+J)) (fun t=>LE (t+J)) K (f/e) (-(dot (v D) (v E0))) K0 cDE
    (fun _=>ip _) (fun _=>eip _) (fun t=>(shares t).2.2.1) (fun t=>(shares t).2.2.2.1)
    (fun _ _=>by change 0<(1:R);grind only) (fun _ _=>by change 0<(1:R);grind only) dpos epos
    oneM oneM b1 b2 (fun _=>LD0 _) (fun _=>LE0 _) dMajor eMajor
    (fun _=>capD _) (fun _=>capE _) (fun t _ _=>cap _ _ _ dg eg de)
    dShrink eShrink dRoom eRoom rDE
    (by simpa only [DZ,Z_D,EZ,Z_E,one,single,id] using WL' _ _ dDE)
  let FZ : Nat→Fin 2→Fin d→R := fun t=>Fin.addCases (m:=1) (n:=1) (motive:=fun _=>Fin d→R) (DZ t) (EZ t)
  let FW : Nat→Fin 2→R := fun t=>Fin.addCases (m:=1) (n:=1) (motive:=fun _=>R) (dwt t) (ewt t)
  have afR i j := three_block_entry_rates_from_pairwise S K AZ DZ EZ θ dwt ewt adR aeR deR i j
  have bfR i j := three_block_entry_rates_from_pairwise S K BZ DZ EZ χ dwt ewt bdR beR deR i j
  have assoc {b' : Nat} (X : Type) (V : Fin b'→X) (U W : Fin 1→X) : entryJoin3 V U W=Fin.addCases (m:=b') (n:=2) (motive:=fun _=>X) V (Fin.addCases (m:=1) (n:=1) (motive:=fun _=>X) U W) := by
    funext j
    refine Fin.addCases (m:=b') (n:=2) (motive:=fun j=>entryJoin3 V U W j=Fin.addCases (m:=b') (n:=2) (motive:=fun _=>X) V (Fin.addCases (m:=1) (n:=1) (motive:=fun _=>X) U W) j) ?_ ?_ j
    · intro j
      rw [show (Fin.castAdd 2 j)=Fin.castAdd 1 (Fin.castAdd 1 j) from Fin.ext rfl,entryJoin3_left]
      rw [show (Fin.castAdd 1 (Fin.castAdd 1 j))=Fin.castAdd 2 j from Fin.ext rfl,Fin.addCases_left]
    · intro j
      refine Fin.cases (n:=1) (motive:=fun j=>entryJoin3 V U W (Fin.natAdd b' j)=Fin.addCases (m:=b') (n:=2) (motive:=fun _=>X) V (Fin.addCases (m:=1) (n:=1) (motive:=fun _=>X) U W) (Fin.natAdd b' j)) ?_ ?_ j
      · rw [show Fin.natAdd b' (0:Fin 2)=Fin.castAdd 1 (Fin.natAdd b' (0:Fin 1)) from Fin.ext (by simp),entryJoin3_middle]
        rw [show Fin.castAdd 1 (Fin.natAdd b' (0:Fin 1))=Fin.natAdd b' (0:Fin 2) from Fin.ext (by simp),Fin.addCases_right]
        rfl
      · intro j
        rw [show Fin.natAdd b' j.succ=Fin.natAdd (b'+1) j from Fin.ext (by dsimp;omega),entryJoin3_right]
        rw [show Fin.natAdd (b'+1) j=Fin.natAdd b' j.succ from Fin.ext (by dsimp;omega),Fin.addCases_right]
        rw [show j.succ=Fin.natAdd 1 j from Fin.ext (by dsimp;omega),Fin.addCases_right]
  have afR' i j : RealConverges (fun t=>S t*S t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (AZ t) (FZ t)) K i j*
    (Fin.addCases (motive:=fun _=>R) (θ t) (FW t)) j/(Fin.addCases (motive:=fun _=>R) (θ t) (FW t)) i) 0 := by
    simpa only [assoc,FZ,FW] using afR i j
  have bfR' i j : RealConverges (fun t=>S t*S t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (BZ t) (FZ t)) K i j*
    (Fin.addCases (motive:=fun _=>R) (χ t) (FW t)) j/(Fin.addCases (motive:=fun _=>R) (χ t) (FW t)) i) 0 := by
    simpa only [assoc,FZ,FW] using bfR i j
  let z := fun t=>entryJoin3 (θ t) (χ t) (FW t)
  have rates := three_block_entry_rates_from_pairwise S K AZ BZ FZ θ χ FW abR afR' bfR'
  have wpos t i : 0<z t i := by
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=2) (motive:=fun i=>0<z t i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>0<z t (Fin.castAdd 2 j)) ?_ ?_ j
      · intro j;simpa only [z,entryJoin3_left] using (boxA t j).1
      · intro j;simpa only [z,entryJoin3_middle] using (boxB t j).1
    · intro j
      rw [show z t (Fin.natAdd ((a+1)+(b+1)) j)=FW t j from entryJoin3_right _ _ _ j]
      exact Fin.addCases (m:=1) (n:=1) (motive:=fun j=>0<FW t j)
        (fun j=>by simpa only [FW,Fin.addCases_left] using dpos t j)
        (fun j=>by simpa only [FW,Fin.addCases_right] using epos t j) j
  have wmass t : finSum (z t)=1 := by
    unfold z entryJoin3
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=2),
        AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    have H : finSum (FW t)=nu t+xi t := by
      simp only [FW,dwt,ewt,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    simp only [Fin.addCases_left,Fin.addCases_right]
    change finSum (θ t)+finSum (χ t)+finSum (FW t)=1
    rw [(ms t).1,(ms t).2,H]
    have T := (shares t).2.2.2.2
    grind only
  have zl t : (fun i=>Z (t+J) (sites i))=entryJoin3 (AZ t) (BZ t) (FZ t) := by
    funext i
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=2)
      (motive:=fun i=>Z (t+J) (sites i)=entryJoin3 (AZ t) (BZ t) (FZ t) i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>Z (t+J) (sites (Fin.castAdd 2 j))=
        entryJoin3 (AZ t) (BZ t) (FZ t) (Fin.castAdd 2 j)) ?_ ?_ j
      · intro j;simp only [sites,entryJoin3_left];rfl
      · intro j;simp only [sites,entryJoin3_middle];rfl
    · intro j
      simp only [sites,entryJoin3_right]
      exact Fin.addCases (m:=1) (n:=1) (motive:=fun j=>Z (t+J) (Fin.addCases (m:=1) (n:=1) (motive:=fun _=>CentroidBlock m) (fun _ : Fin 1=>D) (fun _ : Fin 1=>E0) j)=FZ t j)
        (fun u=>by simp only [Fin.addCases_left,FZ,DZ,Z_D]) (fun u=>by simp only [Fin.addCases_right,FZ,EZ,Z_E]) j
  refine ⟨J,z,wpos,wmass,fun i j=>by simpa only [zl] using rates i j,?_⟩
  intro t i
  have Eq : coordinates (fun j=>Z (t+J) (sites j)) (z t)=
    (fun j=>coordinates (AZ t) (θ t) j+coordinates (BZ t) (χ t) j+(nu t*Z (t+J) D j+xi t*Z (t+J) E0 j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=2),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [sites,z,entryJoin3_left,entryJoin3_middle,entryJoin3_right,FW,dwt,ewt,AZ,BZ,Z_A,Z_B,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  rw [Eq,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
    weighted_projection_residual_commute,weighted_projection_residual_commute,
    fixed_frame_residual_scale,fixed_frame_residual_scale]
  have X : (fun j=> (coordinates (A₂ (t+J)) (θ t) j+coordinates (B₂ (t+J)) (χ t) j)+
      (nu t*Y (t+J) j+xi t*YY (t+J) j))=
      (fun j=>coordinates (A₂ (t+J)) (θ t) j+coordinates (B₂ (t+J)) (χ t) j+nu t*Y (t+J) j+xi t*YY (t+J) j) := by
    funext j;grind only
  change dot (E i) (fun j=> (coordinates (A₂ (t+J)) (θ t) j+coordinates (B₂ (t+J)) (χ t) j)+
      (nu t*Y (t+J) j+xi t*YY (t+J) j))=0
  rw [X]
  exact probe t i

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
