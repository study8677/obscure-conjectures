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
theorem aligned_two_historical_spare_codim_two_seven {m n a b e h f : Nat} {base : List (CentroidBlock m)}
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
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (DV : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=5)
    (DI : CoordinateIndependent (joinVectors E T))
    (DW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (DA : ∀ i,dot (joinVectors E T i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E T i) PB.val=0)
    (DD : ∀ i,dot (joinVectors E T i) (v D)=0)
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
    let X : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>v D))
    let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>0))
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    (RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K ∧
      ((∃ i j : Fin 3,i≠j ∧ Ω i=0 ∧ Ω j=0 ∧ PositivePairCancellation (X i) (X j) ∧
        (∀ k,k≠i→k≠j→dot (X i) (X k)=0 ∧ dot (X j) (X k)=0) ∧
        (∀ k,dot (X i) (y k)=0 ∧ dot (X j) (y k)=0)) ∨
      (PA.weight=0 ∧ PB.weight=0 ∧ (∀ i k,dot (X i) (y k)=0) ∧
        PositiveTripleCancellation PA.val PB.val (v D) ∧
        CoordinateIndependent (Fin.cases PB.val (fun _ : Fin 1=>v D))))) := by
  intro R' τ U V RA RB X Ω
  classical
  let good := fun D=>D∈base
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let F' : Fin (f+1)→CentroidBlock m := Fin.cases (motive:=fun _=>CentroidBlock m) D F
  let Raw : Nat→Fin (2+(f+1))→Fin (n+7)→R :=
    fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun a=>Z (τ t) (F' a))
  let Pr : Nat→Fin (2+(f+1))→Fin (n+7)→R :=
    fun t=>Fin.addCases (Fin.cases (RA t) (fun _ : Fin 1=>RB t)) (fun a=>Z (τ t) (F' a))
  let v0 : Fin 2→Fin (n+7)→R := Fin.cases PA.val (fun _ : Fin 1=>PB.val)
  let w0 : Fin 2→R := Fin.cases PA.weight (fun _ : Fin 1=>PB.weight)
  let Vn : Fin (2+(f+1))→Fin (n+7)→R := Fin.addCases v0 (Fin.cases (v D) y)
  let gn : Fin (2+(f+1))→R := Fin.addCases w0 (Fin.cases 0 (fun _ : Fin f=>1))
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
  have fm u : good (F' u) := Fin.cases (motive:=fun u=>good (F' u)) dg fg u
  have fI : Function.Injective F' := by
    intro a b h
    revert h
    refine Fin.cases (motive:=fun a=>F' a=F' b→a=b) ?_ ?_ a
    · exact Fin.cases (motive:=fun b=>F' 0=F' b→0=b) (fun _=>rfl) (fun b h=>False.elim (df b h)) b
    · intro a
      exact Fin.cases (motive:=fun b=>F' a.succ=F' b→a.succ=b)
        (fun h=>False.elim (df a h.symm)) (fun b h=>congrArg Fin.succ (fi h)) b
  have fsep u vl : ∀ a,F' u≠AA vl a := by
    refine Fin.cases (motive:=fun vl=>∀ a,F' u≠AA vl a) ?_ ?_ vl
    · exact Fin.cases (motive:=fun u=>∀ a,F' u≠AA 0 a) da fa u
    · intro l
      exact Fin.cases (motive:=fun u=>∀ a,F' u≠AA l.succ a) db fb u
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
  let wG := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0
  let wQ := fun t=>compactSiteWeight (fun _ : Fin 1=>RA t) 0
  let wT := fun t=>compactSiteWeight (fun _ : Fin 1=>RB t) 0
  let wt : Nat→Fin (2+(f+1))→R := fun t=>Fin.addCases (Fin.cases (wQ t) (fun _ : Fin 1=>wT t))
    (Fin.cases (wG t) (fun _ : Fin f=>1))
  have wg0 : RealConverges wG 0 := Lτ _ _ (dz ▸ iw _ dg)
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  let head := joinVectors W0 (joinVectors E T)
  let cast : n+5=n+(e+h) := congrArg (fun x=>n+x) dim.symm
  let Head := fun i : Fin (n+5)=>head (Fin.cast cast i)
  have full : CoordinateIndependent Head := independent_rows_cast cast _
    (AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 DI DW)
  have VN z (zW : ∀ i,dot (W0 i) z=0) (zE : ∀ i,dot (joinVectors E T i) z=0) i : dot (Head i) z=0 :=
    Fin.addCases (motive:=fun i=>dot (head i) z=0)
      (fun i=>by simpa only [head,joinVectors,Fin.addCases_left] using zW i)
      (fun i=>by simpa only [head,joinVectors,Fin.addCases_right] using zE i) (Fin.cast cast i)
  have vd i : dot (Head i) (v D)=0 := VN (v D) (geom.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ dg)) DD i
  have vn j i : dot (Head i) (Vn j)=0 := by
    refine Fin.addCases (motive:=fun j=>dot (Head i) (Vn j)=0) ?_ ?_ j
    · intro j
      refine Fin.cases (motive:=fun j=>dot (Head i) (Vn (Fin.castAdd (f+1) j))=0) ?_ ?_ j
      · simpa only [Vn,v0,Fin.addCases_left,Fin.cases_zero] using VN PA.val PA.orthW DA i
      · intro j;simpa only [Vn,v0,Fin.addCases_left,Fin.cases_succ] using VN PB.val PB.orthW DB i
    · intro j
      refine Fin.cases (motive:=fun j=>dot (Head i) (Vn (Fin.natAdd 2 j))=0) ?_ ?_ j
      · simpa only [Vn,Fin.addCases_right,Fin.cases_zero] using vd i
      · intro j;simpa only [Vn,Fin.addCases_right,Fin.cases_succ] using VN (y j) (geom.2.2 _ (fg j) _ (yl j)) (fun i=>DY i j) i
  have wp t i : 0<wt t i := by
    refine Fin.addCases (motive:=fun i=>0<wt t i) ?_ ?_ i
    · intro i
      exact Fin.cases (motive:=fun i=>0<wt t (Fin.castAdd (f+1) i))
        (by simpa only [wt,Fin.addCases_left,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>RA t) 0)
        (fun _=>by simpa only [wt,Fin.addCases_left,Fin.cases_succ] using compact_weight_positive (fun _ : Fin 1=>RB t) 0) i
    · intro i
      exact Fin.cases (motive:=fun i=>0<wt t (Fin.natAdd 2 i))
        (by simpa only [wt,Fin.addCases_right,Fin.cases_zero] using compact_weight_positive (fun _ : Fin 1=>Z (τ t) D) 0)
        (fun _=>by simp only [wt,Fin.addCases_right,Fin.cases_succ];grind only) i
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
      refine Fin.cases (motive:=fun u=>gn (Fin.castAdd (f+1) u)=0→∃ a,Vn (Fin.castAdd (f+1) u) a≠0) ?_ ?_ u
      · intro z;exact massNonzero PA.weight PA.val z PA.mass
      · intro _ z;simpa only [Vn,v0,Fin.addCases_left,Fin.cases_succ] using massNonzero PB.weight PB.val (by simpa only [gn,w0,Fin.addCases_left,Fin.cases_succ] using z) PB.mass
    · intro u
      exact Fin.cases (motive:=fun u=>gn (Fin.natAdd 2 u)=0→∃ a,Vn (Fin.natAdd 2 u) a≠0)
        (fun _=>DV) (fun _ z=>by simp only [gn,Fin.addCases_right,Fin.cases_succ] at z;grind only) u
  have wl u : RealConverges (fun t=>wt t u) (gn u) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (gn u)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (f+1) u)) (gn (Fin.castAdd (f+1) u)))
        PA.limW (fun _=>by simpa only [wt,gn,w0,Fin.addCases_left,Fin.cases_succ,wT,RB,V,τ,R',ActivatedSimplexGuards.withExactScheduleSix] using PB.limW) u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)) (gn (Fin.natAdd 2 u)))
        wg0 (fun _=>by simpa only [wt,gn,Fin.addCases_right,Fin.cases_succ] using limit_const (1:R)) u
  have vl u a : RealConverges (fun t=>wt t u*Pr t u a) (Vn u a) := by
    refine Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u a) (Vn u a)) ?_ ?_ u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.castAdd (f+1) u)*Pr t (Fin.castAdd (f+1) u) a) (Vn (Fin.castAdd (f+1) u) a))
        (PA.limV a) (fun _=>by simpa only [wt,Pr,Vn,v0,Fin.addCases_left,Fin.cases_succ,wT,RB,V,τ,R',ActivatedSimplexGuards.withExactScheduleSix] using PB.limV a) u
    · intro u
      exact Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)*Pr t (Fin.natAdd 2 u) a) (Vn (Fin.natAdd 2 u) a))
        (Lτ _ _ (iv _ dg a))
        (fun u=>by simpa only [wt,Pr,Vn,F',Fin.addCases_right,Fin.cases_succ,Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u a)) u
  rcases compact_normal_codim_no_extra_guards (n:=n+5) (d:=2) Head full Raw Pr K wt gn Vn vn wp nz wl vl rel with done|⟨r,I,c,lo,_hi,Ii,Iz,cp,cz,bas,ort,_full⟩
  · left
    let ar' : Fin 2→Nat := Fin.cases a (fun _=>b)
    have qt u : ar' u+1=ar u := Fin.cases (motive:=fun u=>ar' u+1=ar u) rfl (fun _=>rfl) u
    let I := fun u (a : Fin (ar' u+1))=>Fin.cast (qt u) a
    let AT := fun u a=>AA u (I u a)
    let LT := fun t u a=>la t u (I u a)
    have Dd u : ∀ a,D≠AA u a := Fin.cases (motive:=fun u=>∀ a,D≠AA u a) da (fun _=>db) u
    have ed : HasTargetDotEdges (f+1) Raw := by simpa only [show 2+(f+1)-2=f+1 by omega] using done
    have Xeq t : (fun u=>coordinates (fun a=>Z (τ t) (AT u a)) (LT t u))=
        Fin.cases (U t) (fun _ : Fin 1=>V t) := by
      funext u a
      have ee := cast_fin_sum (qt u) (fun b=>la t u b*Z (τ t) (AA u b) a)
      change coordinates (fun a=>Z (τ t) (AT u a)) (LT t u) a=_
      refine ee.trans ?_
      exact Fin.cases (motive:=fun u=>finSum (fun b=>la t u b*Z (τ t) (AA u b) a)=
        Fin.cases (motive:=fun _=>Fin (n+7)→R) (U t) (fun _ : Fin 1=>V t) u a) rfl (fun _=>rfl) u
    have Feq t : (fun a=>Z (τ t) (F' a))=
        Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a)) ∘
        Fin.cast (by omega : f+1=1+f) := by
      funext a
      refine Fin.cases (motive:=fun a=>Z (τ t) (F' a)=
        Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a))
          (Fin.cast (by omega : f+1=1+f) a)) ?_ ?_ a
      · rw [show Fin.cast (by omega : f+1=1+f) 0=Fin.castAdd f (0:Fin 1) from Fin.ext rfl,Fin.addCases_left]
        rfl
      · intro a
        rw [show Fin.cast (by omega : f+1=1+f) a.succ=Fin.natAdd 1 a from Fin.ext (by simp;omega),Fin.addCases_right]
        rfl
    let gi : Fin (2+(1+f))→Fin (2+(f+1)) := Fin.cast (by omega)
    have giI : Function.Injective gi := fun _ _ h=>Fin.ext (congrArg (fun k : Fin (2+(f+1))=>k.val) h)
    have li t : Raw t ∘ gi = Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun u=>coordinates (fun a=>Z (τ t) (AT u a)) (LT t u))
      (Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a))) := by
      funext j
      rw [Xeq]
      refine Fin.addCases (motive:=fun j=>Raw t (gi j)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
        (Fin.cases (U t) (fun _ : Fin 1=>V t))
        (Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a))) j) ?_ ?_ j
      · intro j
        rw [show gi (Fin.castAdd (1+f) j)=Fin.castAdd (f+1) j from Fin.ext rfl]
        simp only [Raw,Fin.addCases_left]
      · intro j
        rw [show gi (Fin.natAdd 2 j)=Fin.natAdd 2 (Fin.cast (by omega : 1+f=f+1) j) from Fin.ext rfl]
        simp only [Raw,Fin.addCases_right]
        have H := congrFun (Feq t) (Fin.cast (by omega : 1+f=f+1) j)
        have E : Fin.cast (by omega : f+1=1+f) (Fin.cast (by omega : 1+f=f+1) j)=j := Fin.ext rfl
        simpa only [Function.comp_apply,E] using H
    let New : Nat→Fin (2+(1+f))→Fin (n+7)→R := fun t k=>Raw t (gi k)
    let back : Fin (2+(f+1))→Fin (2+(1+f)) := Fin.cast (by omega)
    have bk : Function.Injective back := fun _ _ h=>Fin.ext (congrArg (fun i : Fin (2+(1+f))=>i.val) h)
    have Eq t i : New t (back i)=Raw t i := by
      change Raw t (gi (back i))=Raw t i
      rw [show gi (back i)=i from Fin.ext rfl]
    have gd := target_dot_edges_injective_lift New back bk (by simpa only [Eq] using ed)
    refine append_guard_family_sized_witness ar' good Z F AT (fun _ : Fin 1=>D)
      (fun u a=>aa u (I u a)) (fun _=>dg) (fun _ u a=>Dd u (I u a))
      (fun _ _ _=>Subsingleton.elim _ _) (fun u v ne a b=>dd u v ne (I u a) (I v b))
      (fun u a b=>Ne.symm (fsep b.succ u (I u a))) (fun _=>df) τ ts LT
      (fun t u a=>laP t u (I u a)) (fun t u=>(cast_fin_sum (qt u) (la t u)).trans (laM t u)) ?_
    have eq1 : New=fun t=>Raw t ∘ gi := rfl
    rwa [eq1,funext li] at gd
  · right
    have AB : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K := by
      have ne : Fin.castAdd (f+1) (0:Fin 2)≠Fin.castAdd (f+1) (1:Fin 2) := fun h=>Nat.noConfusion (congrArg (fun i : Fin (2+(f+1))=>i.val) h)
      simpa only [Raw,Pr,Fin.addCases_left,Fin.cases_zero,
        show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using rel _ _ ne
    refine ⟨AB,?_⟩
    have eqX : Fin.lastCases (motive:=fun _=>Fin (n+7)→R) (v D) v0=X := by
      funext i
      have all : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
      rcases all i with rfl|rfl|rfl <;> rfl
    have eqW : Fin.lastCases (motive:=fun _=>R) 0 w0=Ω := by
      funext i
      have all : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
      rcases all i with rfl|rfl|rfl <;> rfl
    let site : Fin 3→Fin (2+(f+1)) := fun i=>⟨i.val,by have h:=i.isLt;omega⟩
    have hit (u : Fin (2+(f+1))) : gn u=0→∃ j,site j=u := by
      refine Fin.addCases (motive:=fun u=>gn u=0→∃ j,site j=u) ?_ ?_ u
      · intro i _
        exact ⟨i.castSucc,Fin.ext rfl⟩
      · intro j
        refine Fin.cases (motive:=fun j=>gn (Fin.natAdd 2 j)=0→∃ i,site i=Fin.natAdd 2 j) ?_ ?_ j
        · intro _
          exact ⟨2,Fin.ext rfl⟩
        · intro j e
          have h : (1:R)=0 := by simpa only [gn,Fin.addCases_right,Fin.cases_succ] using e
          grind only
    let pick i := Classical.choose (hit (I i) (Iz i))
    have pe i : site (pick i)=I i := Classical.choose_spec (hit (I i) (Iz i))
    have pi : Function.Injective pick := fun i j e=>Ii ((pe i).symm.trans ((congrArg site e).trans (pe j)))
    have bd := fin_injective_length_le pick pi
    have hi : r≤2 := by omega
    rcases three_ray_positive_circuit w0 v0 (v D) y I c lo hi Ii cp Iz cz bas ort with two|⟨wz,yz,tr,ind⟩
    · exact Or.inl (by simpa only [eqX,eqW] using two)
    · have xr : (fun i : Fin 2=>X i.succ)=Fin.cases PB.val (fun _ : Fin 1=>v D) := by
        funext i
        have all : ∀ i : Fin 2,i=0 ∨ i=1 := by decide
        rcases all i with rfl|rfl <;> rfl
      rw [eqW] at wz
      rw [eqX] at tr ind yz
      exact Or.inr ⟨wz 0,wz 1,yz,tr,xr ▸ ind⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
