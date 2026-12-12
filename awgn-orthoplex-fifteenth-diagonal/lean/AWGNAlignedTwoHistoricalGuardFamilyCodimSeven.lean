import AWGNThreeRayPositiveCircuit
import AWGNCompactNormalCodimNoExtraGuards
import AWGNAlignedTwoHistoryArbitraryArityNoSparePlaneSeven
import AWGNPreparedFamilyRelativeScores
import AWGNThreeRayPlaneCircuit
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem aligned_two_historical_guard_family_codim_seven {m n a b e h f g r : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {T : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base)
    (ba : ∀ i j,B i≠A j)
    (D : Fin g→CentroidBlock m) (dg : ∀ k,D k∈base) (dz : ∀ k,ω (D k)=0) (di : Function.Injective D)
    (da : ∀ k i,D k≠A i) (db : ∀ k i,D k≠B i)
    (DV : ∀ k,∃ j,v (D k) j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ k i,D k≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : (e+h)+r=7) (gr : r=g+1)
    (DI : CoordinateIndependent (joinVectors E T))
    (DW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (DA : ∀ i,dot (joinVectors E T i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E T i) PB.val=0)
    (DD : ∀ i k,dot (joinVectors E T i) (v (D k))=0)
    (DY : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    let R' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (R'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    let F' : Fin (g+f)→CentroidBlock m := Fin.addCases D F
    let Raw : Nat→Fin (2+(g+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun a=>Z (τ t) (F' a))
    let Pr : Nat→Fin (2+(g+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (RA t) (fun _ : Fin 1=>RB t)) (fun a=>Z (τ t) (F' a))
    let v0 : Fin 2→Fin (n+7)→R := Fin.cases PA.val (fun _ : Fin 1=>PB.val)
    let w0 : Fin 2→R := Fin.cases PA.weight (fun _ : Fin 1=>PB.weight)
    let Vn : Fin (2+(g+f))→Fin (n+7)→R := Fin.addCases v0 (Fin.addCases (fun k=>v (D k)) y)
    let gn : Fin (2+(g+f))→R := Fin.addCases w0 (Fin.addCases (fun _ : Fin g=>0) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (2+g) (fun D=>D∈base) Z F (f+1)) ∨
    ((∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) ∧
     ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(g+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤r ∧ Function.Injective I ∧ (∀ i,gn (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>Vn (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>Vn (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (Vn (I i)) (Vn j)=0) ∧
      (a=r→∀ j,(∀ i,I i≠j)→0<gn j ∧ Vn j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0)) := by
  intro R' τ U V RA RB F' Raw Pr v0 w0 Vn gn
  classical
  let good := fun D=>D∈base
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let ar : Fin 2→Nat := Fin.cases (a+1) (fun _=>b+1)
  let AA : (u : Fin 2)→Fin (ar u)→CentroidBlock m := Fin.cases (motive:=fun u=>Fin (ar u)→CentroidBlock m) A (fun _=>B)
  let la : Nat→(u : Fin 2)→Fin (ar u)→R := fun t=>Fin.cases (motive:=fun u=>Fin (ar u)→R)
    (L.θ (σ t)) (fun _=>R'.θ (σ t))
  let prep : ∀ u,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
    (AA u) (fun t=>la t u) := Fin.cases
      (motive:=fun u=>PreparedBlockCrossBudget _ _ o good _ K S (AA u) (fun t=>la t u))
      PA.block (fun _=>PB.block)
  have aa u : ∀ a,good (AA u a) := Fin.cases (motive:=fun u=>∀ a,good (AA u a)) ag (fun _=>bg) u
  have dd u v (ne : u≠v) : ∀ a b,AA u a≠AA v b := by
    revert ne
    refine Fin.cases (motive:=fun u=>u≠v→∀ a b,AA u a≠AA v b) ?_ ?_ u
    · exact Fin.cases (motive:=fun v=>0≠v→∀ a b,AA 0 a≠AA v b)
        (fun h=>(h rfl).elim) (fun _ _ a b=>Ne.symm (ba b a)) v
    · intro u
      exact Fin.cases (motive:=fun v=>u.succ≠v→∀ a b,AA u.succ a≠AA v b)
        (fun _=>ba) (fun b no=> (no (congrArg Fin.succ (Subsingleton.elim u b))).elim) v
  have fm u : good (F' u) := Fin.addCases (motive:=fun u=>good (F' u))
    (fun k=>by simpa only [F',Fin.addCases_left] using dg k)
    (fun k=>by simpa only [F',Fin.addCases_right] using fg k) u
  have fI : Function.Injective F' := fin_join_injective_disjoint D F di fi df
  have fsep u vl : ∀ a,F' u≠AA vl a := by
    refine Fin.cases (motive:=fun vl=>∀ a,F' u≠AA vl a) ?_ ?_ vl
    · exact Fin.addCases (motive:=fun u=>∀ a,F' u≠AA 0 a)
        (fun k a=>by rw [show F' _=D k from Fin.addCases_left k];change D k≠A a;exact da k a)
        (fun k a=>by rw [show F' _=F k from Fin.addCases_right k];change F k≠A a;exact fa k a) u
    · intro l
      exact Fin.addCases (motive:=fun u=>∀ a,F' u≠AA l.succ a)
        (fun k a=>by rw [show F' _=D k from Fin.addCases_left k];change D k≠B a;exact db k a)
        (fun k a=>by rw [show F' _=F k from Fin.addCases_right k];change F k≠B a;exact fb k a) u
  have laP t u : ∀ a,0≤la t u a := Fin.cases (motive:=fun u=>∀ a,0≤la t u a)
    (fun a=>le_of_lt (L.tp (σ t) a)) (fun _ a=>le_of_lt (R'.tp (σ t) a)) u
  have laM t u : finSum (la t u)=1 := Fin.cases (motive:=fun u=>finSum (la t u)=1)
    (L.tm (σ t)) (fun _=>R'.tm (σ t)) u
  have relative := prepared_block_family_relative_scores ar (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
    (fun t=>s (τ t)) K S (fun t=>sp (τ t)) AA aa dd la laP laM prep F' fm fsep
    (fun t a b ne=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fm a) (fm b) (fun e=>ne (fI e)))
  have rel u v (ne : u≠v) : RelativeScoreTail (fun t=>dot (Raw t u) (Raw t v)) (fun t=>dot (Pr t u) (Pr t v)) K := by
    have Araw t : (fun a=>coordinates (fun b=>Z (τ t) (AA a b)) (la t a))=Fin.cases (U t) (fun _ : Fin 1=>V t) := by
      funext a
      exact Fin.cases (motive:=fun a=>coordinates (fun b=>Z (τ t) (AA a b)) (la t a)=Fin.cases (U t) (fun _ : Fin 1=>V t) a)
        rfl (fun _=>rfl) a
    have Apr t : (fun a=>orthogonalResidual (fun b=>W (τ t) ((prep a).p b)) ((prep a).hp t)
        (coordinates (fun b=>Z (τ t) (AA a b)) (la t a)))=Fin.cases (RA t) (fun _ : Fin 1=>RB t) := by
      funext a
      exact Fin.cases (motive:=fun a=>orthogonalResidual (fun b=>W (τ t) ((prep a).p b)) ((prep a).hp t)
        (coordinates (fun b=>Z (τ t) (AA a b)) (la t a))=Fin.cases (RA t) (fun _ : Fin 1=>RB t) a) rfl (fun _=>rfl) a
    simpa only [Araw,Apr,Raw,Pr] using relative u v ne
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  let head := joinVectors W0 (joinVectors E T)
  let cast : n+(7-r)=n+(e+h) := by omega
  let Head := fun i : Fin (n+(7-r))=>head (Fin.cast cast i)
  have full : CoordinateIndependent Head := independent_rows_cast cast _
    (AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 DI DW)
  have VN z (zW : ∀ i,dot (W0 i) z=0) (zE : ∀ i,dot (joinVectors E T i) z=0) i : dot (Head i) z=0 :=
    Fin.addCases (motive:=fun i=>dot (head i) z=0)
      (fun i=>by simpa only [head,joinVectors,Fin.addCases_left] using zW i)
      (fun i=>by simpa only [head,joinVectors,Fin.addCases_right] using zE i) (Fin.cast cast i)
  have vd k i : dot (Head i) (v (D k))=0 := VN (v (D k)) (geom.2.1 _ (dg k) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ (dg k))) (fun i=>DD i k) i
  have vn j i : dot (Head i) (Vn j)=0 := by
    refine Fin.addCases (motive:=fun j=>dot (Head i) (Vn j)=0) ?_ ?_ j
    · intro j
      refine Fin.cases (motive:=fun j=>dot (Head i) (Vn (Fin.castAdd (g+f) j))=0) ?_ ?_ j
      · simpa only [Vn,v0,Fin.addCases_left,Fin.cases_zero] using VN PA.val PA.orthW DA i
      · intro j;simpa only [Vn,v0,Fin.addCases_left,Fin.cases_succ] using VN PB.val PB.orthW DB i
    · intro j
      refine Fin.addCases (motive:=fun j=>dot (Head i) (Vn (Fin.natAdd 2 j))=0) ?_ ?_ j
      · intro k;simpa only [Vn,Fin.addCases_right,Fin.addCases_left] using vd k i
      · intro j;simpa only [Vn,Fin.addCases_right] using VN (y j) (geom.2.2 _ (fg j) _ (yl j)) (fun i=>DY i j) i
  let wD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D k)) 0
  let wQ := fun t=>compactSiteWeight (fun _ : Fin 1=>RA t) 0
  let wT := fun t=>compactSiteWeight (fun _ : Fin 1=>RB t) 0
  let wt : Nat→Fin (2+(g+f))→R := fun t=>Fin.addCases (Fin.cases (wQ t) (fun _ : Fin 1=>wT t))
    (Fin.addCases (wD t) (fun _ : Fin f=>1))
  have wg0 k : RealConverges (fun t=>wD t k) 0 := Lτ _ _ (dz k ▸ iw _ (dg k))
  have wp t u : 0<wt t u := by
    refine Fin.addCases (motive:=fun u=>0<wt t u) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>0<wt t (Fin.castAdd (g+f) u))
        (by simpa only [wt,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>RA t) 0)
        (fun _=>by simpa only [wt,Fin.addCases_left,Fin.cases_succ] using compact_weight_positive (fun _ : Fin 1=>RB t) 0) u
    · intro u
      exact Fin.addCases (motive:=fun u=>0<wt t (Fin.natAdd 2 u))
        (fun k=>by simpa only [wt,Fin.addCases_right,Fin.addCases_left] using
          compact_weight_positive (fun _ : Fin 1=>Z (τ t) (D k)) 0)
        (fun _=>by simp only [wt,Fin.addCases_right];grind only) u
  have massNonzero (u : R) (x : Fin (n+7)→R) (hz : u=0) (hm : u+coordSize x=1) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [hz,E] at hm
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at hm
    grind only
  have nz u : gn u=0→∃ a,Vn u a≠0 := by
    refine Fin.addCases (motive:=fun u=>gn u=0→∃ a,Vn u a≠0) ?_ ?_ u
    · intro u
      refine Fin.cases (motive:=fun u=>gn (Fin.castAdd (g+f) u)=0→∃ a,Vn (Fin.castAdd (g+f) u) a≠0) ?_ ?_ u
      · intro z;exact massNonzero PA.weight PA.val z PA.mass
      · intro _ z;simpa only [Vn,v0,Fin.addCases_left,Fin.cases_succ] using massNonzero PB.weight PB.val (by simpa only [gn,w0,Fin.addCases_left,Fin.cases_succ] using z) PB.mass
    · intro u
      exact Fin.addCases (motive:=fun u=>gn (Fin.natAdd 2 u)=0→∃ a,Vn (Fin.natAdd 2 u) a≠0)
        (fun k _=>by simpa only [Vn,Fin.addCases_right,Fin.addCases_left] using DV k)
        (fun _ z=>by simp only [gn,Fin.addCases_right] at z;grind only) u
  have wl u : RealConverges (fun t=>wt t u) (gn u) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (gn u)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (g+f) u)) (gn (Fin.castAdd (g+f) u)))
        (by simpa only [wt,gn,w0,Fin.addCases_left,Fin.cases_zero] using PA.limW)
        (fun _=>by simpa only [wt,gn,w0,Fin.addCases_left,Fin.cases_succ,wT,RB,V,τ,R',ActivatedSimplexGuards.withExactScheduleSix] using PB.limW) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)) (gn (Fin.natAdd 2 u)))
        (fun k=>by simpa only [wt,gn,w0,Fin.addCases_right,Fin.addCases_left] using wg0 k)
        (fun _=>by simpa only [wt,gn,w0,Fin.addCases_right] using limit_const (1:R)) u
  have vl u a : RealConverges (fun t=>wt t u*Pr t u a) (Vn u a) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u a) (Vn u a)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (g+f) u)*Pr t (Fin.castAdd (g+f) u) a) (Vn (Fin.castAdd (g+f) u) a))
        (by simpa only [wt,Pr,Vn,v0,Fin.addCases_left,Fin.cases_zero] using PA.limV a)
        (fun _=>by simpa only [wt,Pr,Vn,v0,Fin.addCases_left,Fin.cases_succ,wT,RB,V,τ,R',ActivatedSimplexGuards.withExactScheduleSix] using PB.limV a) u
    · intro u
      exact Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)*Pr t (Fin.natAdd 2 u) a) (Vn (Fin.natAdd 2 u) a))
        (fun k=>by simpa only [wt,Pr,Vn,v0,F',Fin.addCases_right,Fin.addCases_left] using Lτ _ _ (iv _ (dg k) a))
        (fun u=>by simpa only [wt,Pr,Vn,v0,F',Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u a)) u
  have dim' : (n+(7-r))+r=n+7 := by omega
  let render := fun (x : Fin (n+7)→R) (j : Fin ((n+(7-r))+r))=>x (Fin.cast dim' j)
  have rew (x y : Fin (n+7)→R) : dot (render x) (render y)=dot x y :=
    finSum_cast_real dim' (fun j=>x j*y j)
  have back (j : Fin (n+7)) : Fin.cast dim' (Fin.cast dim'.symm j)=j := Fin.ext rfl
  have Gi' : CoordinateIndependent (fun j=>render (Head j)) := by
    intro v l i
    apply full v _ i
    intro j
    have b := l (Fin.cast dim'.symm j)
    simpa only [render,back] using b
  have result := compact_normal_codim_no_extra_guards (fun j=>render (Head j)) Gi'
    (fun t k=>render (Raw t k)) (fun t k=>render (Pr t k)) K wt gn (fun k=>render (Vn k))
    (fun a b=>by simpa only [rew] using vn a b) wp
    (fun j z=>let ⟨k,nk⟩:=nz j z; ⟨Fin.cast dim'.symm k,by simpa only [render,back] using nk⟩)
    wl (fun i j=>vl i (Fin.cast dim' j)) (fun i j ne=>by simpa only [rew] using rel i j ne)
  rcases result with good'|⟨a,I,c',lo,hi,ii,iz,cp,cz,bs,orth,full⟩
  · left
    let ar' : Fin 2→Nat := Fin.cases a (fun _ : Fin 1=>b)
    have qt u : ar' u+1=ar u := Fin.cases (motive:=fun u=>ar' u+1=ar u) rfl (fun _=>rfl) u
    let I := fun u (a : Fin (ar' u+1))=>Fin.cast (qt u) a
    let AT := fun u a=>AA u (I u a)
    let LT := fun t u a=>la t u (I u a)
    have Dd k u : ∀ a,D k≠AA u a := Fin.cases (motive:=fun u=>∀ a,D k≠AA u a) (da k) (fun _=>db k) u
    have ed' : HasTargetDotEdges (2+(g+f)-r) Raw := by
      rcases good' with ⟨L,H⟩
      exact ⟨L,by simpa only [rew] using H⟩
    have ed : HasTargetDotEdges (f+1) Raw := by simpa only [show 2+(g+f)-r=f+1 by omega] using ed'
    have Xeq t : (fun u=>coordinates (fun a=>Z (τ t) (AT u a)) (LT t u))=
        Fin.cases (U t) (fun _ : Fin 1=>V t) := by
      funext u a
      have ee := cast_fin_sum (qt u) (fun b=>la t u b*Z (τ t) (AA u b) a)
      change coordinates (fun a=>Z (τ t) (AT u a)) (LT t u) a=_
      refine ee.trans ?_
      exact Fin.cases (motive:=fun u=>finSum (fun b=>la t u b*Z (τ t) (AA u b) a)=
        Fin.cases (motive:=fun _=>Fin (n+7)→R) (U t) (fun _ : Fin 1=>V t) u a)
        rfl (fun _=>rfl) u
    refine append_guard_family_sized_witness ar' good Z F AT D
      (fun u a=>aa u (I u a)) dg (fun k u a=>Dd k u (I u a))
      di (fun u v ne a b=>dd u v ne (I u a) (I v b))
      (fun u a b=>by simpa only [F',Fin.addCases_right,AT] using Ne.symm (fsep (Fin.natAdd g b) u (I u a))) df τ ts LT
      (fun t u a=>laP t u (I u a)) (fun t u=>(cast_fin_sum (qt u) (la t u)).trans (laM t u)) ?_
    have Feq t : (fun a=>Z (τ t) (F' a))=Fin.addCases (fun k=>Z (τ t) (D k)) (fun k=>Z (τ t) (F k)) := by
      funext a
      exact Fin.addCases (motive:=fun a=>Z (τ t) (F' a)=Fin.addCases
        (motive:=fun _=>Fin (n+7)→R) (fun k=>Z (τ t) (D k)) (fun k=>Z (τ t) (F k)) a)
        (fun k=>by simp only [F',Fin.addCases_left]) (fun k=>by simp only [F',Fin.addCases_right]) a
    simpa only [Xeq,←Feq] using ed
  · right
    refine ⟨rel,a,I,c',lo,hi,ii,iz,cp,?_,?_,?_,?_⟩
    · funext j
      have h := congrFun cz (Fin.cast dim'.symm j)
      simpa only [coordinates,render,back] using h
    · intro j v h
      apply bs j v
      intro k
      exact h (Fin.cast dim' k)
    · intro j out k
      simpa only [rew] using orth j out k
    · intro ar j out
      obtain ⟨p,z,l⟩ := full ar j out
      refine ⟨p,funext (fun k=>?_),fun k=>?_⟩
      · simpa only [render,back] using congrFun z (Fin.cast dim'.symm k)
      · simpa only [render,back] using l (Fin.cast dim'.symm k)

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
