import AWGNSecondNormalizedUnionTransfer
import AWGNSecondBalanceCrossRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt)

theorem limit_three_fixed_linear_terms
    (x y z : Nat→R) (A B C : R)
    (xl : RealConverges x 0) (yl : RealConverges y 0) (zl : RealConverges z 0) :
    RealConverges (fun t=>A*x t+B*y t+C*z t) 0 := by
  have X := limit_mul _ _ _ _ (limit_const A) xl
  have Y := limit_mul _ _ _ _ (limit_const B) yl
  have Z := limit_mul _ _ _ _ (limit_const C) zl
  rw [AwgnFieldToolkit.mul_zero] at X Y Z
  have L := limit_add _ _ _ _ (limit_add _ _ _ _ X Y) Z
  rwa [AwgnFieldToolkit.zero_add,AwgnFieldToolkit.zero_add] at L

theorem second_physical_projection_budget_tail {m n r b f d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m) (B : CentroidBlock m)
    (good : CentroidBlock m→Prop) (ag : ∀ i,good (A i)) (bg : good B)
    (Bd : ∀ i,B≠A i) (s : Nat→R) (K H Q S G : R) (sP : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin ((r+b)+f)→Fin n) (ρ : Fin r→Fin 2)
    (pi : ∀ i j,p i=p j→i=j)
    (Ao : ∀ i,o (p (triA i))=A (ρ i)) (Bo : ∀ j,o (p (triB j))=B)
    (hE : ∀ t,CoordinateIndependent (fun i : Fin (r+b)=>W t (p (Fin.castAdd f i))))
    (α θ : Nat→Fin 2→R) (γ : Nat→Fin 3→R) (rW LA wM uB : Nat→R) (J C : R)
    (wP : ∀ t,0<wM t) (uP : ∀ t,0<uB t) (rP : ∀ t,0<rW t) (Cp : 0<C)
    (αP : ∀ t i,0<α t i) (γP : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (θB : ∀ t i,α t i/2≤θ t i ∧ θ t i≤2*α t i)
    (γA : ∀ t i,γ t (Fin.castAdd 1 i)*(1+rW t)=θ t i) (γB : ∀ t,γ t 2*(1+rW t)=rW t)
    (LA0 : ∀ t,0≤LA t)
    (bal : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (oldL : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (D_L : RealConverges (fun t=>wM t*uB t*finSum (fun i=>α t i*(K-dot (Z t (A i)) (Z t B)))) J)
    (r_L : RealConverges (fun t=>wM t*rW t/uB t) C)
    (aRate : ∀ i,RealConverges (fun t=>s t/(wM t*α t i)) 0)
    (bRate : RealConverges (fun t=>s t/uB t) 0) :
    let E := fun t (i : Fin (r+b))=>W t (p (Fin.castAdd f i))
    let src : Fin 3→CentroidBlock m := Fin.addCases (m:=2) (n:=1) A (fun _=>B)
    let U := fun t=>coordinates (fun i=>Z t (src i)) (γ t)
    let P := fun t=>orthogonalResidual (E t) (hE t) (U t)
    ∃ a b0 : Nat→R,
      (∀ t,0≤a t) ∧ (∀ t,0≤b0 t) ∧ RealConverges a 0 ∧
      (∀ D,good D→RealConverges (fun t=>b0 t*centroidRawProfile (Z t D)) 0) ∧
      ∃ N,∀ t,N≤t→
        (∀ D,good D→(∀ j,D≠A j)→D≠B→
         realAbs (dot (U t) (Z t D)-dot (P t) (Z t D))≤a t*(K-dot (U t) (Z t D))) ∧
        (∀ i,(∀ j,o i≠A j)→o i≠B→
         realAbs (dot (W t i) (P t))≤b0 t*(K-dot (U t) (Z t (o i)))) := by
  intro E src U P
  obtain ⟨shr,_,H0,Q0,S0,G0,og,wi,wl,own0,same0,gc,xc,sm,gs,xs,cap⟩ := frame
  let N := fun t D=>centroidRawProfile (Z t D)
  let D := fun t=>finSum (fun i=>α t i*(K-dot (Z t (A i)) (Z t B)))
  let old := fun t=>s t*s t*LA t*finSum (fun i=>α t i*N t (A i))
  let ca := fun t i=>s t*s t*rW t*D t/(α t i*α t i)
  let cb := fun t=>s t*s t*D t/rW t
  let η := fun t=>4*(r:R)*H*old t+2*(b:R)*G*(ca t 0+ca t 1)+2*(r:R)*G*cb t
  let M := fun t=>4*Q*old t+2*S*(ca t 0+ca t 1)+2*S*cb t
  have cL i := second_balance_cross_relative_rates s wM uB (fun t=>α t i) rW D J C Cp wP uP
    (fun t=>αP t i) rP D_L r_L (aRate i) bRate
  have cA i : RealConverges (fun t=>ca t i) 0 := by
    have Z := (cL i).1
    have E : (fun t=>s t*s t*D t*rW t/(α t i*α t i))=(fun t=>ca t i) := by
      funext t
      unfold ca
      have ZZ : s t*s t*D t*rW t=s t*s t*rW t*D t := by grind only
      rw [ZZ]
    rwa [E] at Z
  have caL : RealConverges (fun t=>ca t 0+ca t 1) 0 := by
    have X := limit_add _ _ _ _ (cA 0) (cA 1)
    rwa [AwgnFieldToolkit.zero_add] at X
  have ηL : RealConverges η 0 := limit_three_fixed_linear_terms _ _ _ _ _ _ oldL caL (cL 0).2
  have ML : RealConverges M 0 := limit_three_fixed_linear_terms _ _ _ _ _ _ oldL caL (cL 0).2
  have M0 t : 0≤M t := by
    have D0 : 0≤D t := AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (le_of_lt (αP t i))
      (by have P := cap t _ _ (ag i) bg (Ne.symm (Bd i));grind only))
    have s2 := mul_nonneg (le_of_lt (sP t)) (le_of_lt (sP t))
    have X := mul_nonneg (mul_nonneg s2 D0) (le_of_lt (rP t))
    have c0 i : 0≤ca t i := by
      have Q := mul_pos (αP t i) (αP t i)
      have eq : ca t i*(α t i*α t i)=s t*s t*rW t*D t :=
        AwgnFieldToolkit.div_mul_cancel (a:=s t*s t*rW t*D t) (b:=α t i*α t i) (by grind only)
      by_cases h : 0≤ca t i
      · exact h
      · have L := mul_pos (show 0< -(ca t i) by grind only) Q
        grind only
    have cb0 : 0≤cb t := by
      have eq : cb t*rW t=s t*s t*D t := AwgnFieldToolkit.div_mul_cancel (by have H:=rP t;grind only)
      by_cases h : 0≤cb t
      · exact h
      · have L := mul_pos (show 0< -(cb t) by grind only) (rP t)
        have U := mul_nonneg s2 D0
        grind only
    have P := AwgnFieldProjection.finSum_nonneg (fun i=>α t i*N t (A i))
      (fun i=>mul_nonneg (le_of_lt (αP t i)) (centroid_raw_profile_nonneg _))
    have old0 : 0≤old t := mul_nonneg (mul_nonneg s2 (LA0 t)) P
    have E1 := mul_nonneg (mul_nonneg (show (0:R)≤4 by grind) Q0) old0
    have E2 := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) S0) (show 0≤ca t 0+ca t 1 by
      have P:=c0 0;have Q:=c0 1;grind only)
    have E3 := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) S0) cb0
    dsimp [M]
    grind only
  let a := fun t=>2*M t*S*((r+b:Nat):R)
  let b0 := fun t=>s t*(S+2*M t*G*((r+b:Nat):R))
  have a0 t : 0≤a t := mul_nonneg (mul_nonneg (mul_nonneg (by grind only) (M0 t)) S0) (nat_real_nonnegative _)
  have bn0 t : 0≤b0 t := by
    have H := mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) (M0 t)) G0) (nat_real_nonnegative (r+b))
    exact mul_nonneg (le_of_lt (sP t)) (by grind only)
  have aL : RealConverges a 0 := by
    have X := limit_mul _ _ _ _ (limit_const ((2:R)*S*((r+b:Nat):R))) ML
    rw [AwgnFieldToolkit.mul_zero] at X
    have eq : (fun t=>(2*S*((r+b:Nat):R))*M t)=a := by funext t;unfold a;grind only
    rwa [eq] at X
  have bL (D : CentroidBlock m) (Dg : good D) : RealConverges (fun t=>b0 t*N t D) 0 := by
    have X := limit_mul _ _ _ _ (limit_const ((2:R)*G*((r+b:Nat):R))) ML
    rw [AwgnFieldToolkit.mul_zero] at X
    have Y := limit_add _ _ _ _ (limit_const S) X
    rw [AwgnFieldToolkit.add_zero] at Y
    have Z := limit_mul _ _ _ _ Y (shr D Dg)
    rw [AwgnFieldToolkit.mul_zero] at Z
    have eq : (fun t=>(S+(2*G*((r+b:Nat):R))*M t)*(s t*N t D))=(fun t=>b0 t*N t D) := by
      funext t;unfold b0;grind only
    rwa [eq] at Z
  obtain ⟨J,HJ⟩ := ηL (1/2) (by grind only)
  refine ⟨a,b0,a0,bn0,aL,bL,J,fun t ht=>?_⟩
  have cut : η t≤1/2 := by have X := (HJ t ht).1;grind only
  let ρ' : Fin (r+b)→Fin 3 := Fin.addCases (fun i=>Fin.castAdd 1 (ρ i)) (fun _=>2)
  let XA := fun i=>Z t (A i)
  let Y := Z t B
  let EA := fun i : Fin r=>W t (p (triA i))
  let EB := fun i : Fin b=>W t (p (triB i))
  have EE : E t=AwgnFieldProjection.joinVectors EA EB := by
    funext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simp [E,EA,AwgnFieldProjection.joinVectors,triA]
    · simp [E,EB,AwgnFieldProjection.joinVectors,triB]
  have owner (i : Fin (r+b)) : o (p (Fin.castAdd f i))=src (ρ' i) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [src,ρ',Fin.addCases_left,triA] using Ao i
    · simpa only [src,ρ',Fin.addCases_right,show (2:Fin 3)=Fin.natAdd 2 (0:Fin 1) from rfl,triB] using Bo i
  have Xgood (i : Fin 3) : good (src i) := by
    refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
    · simpa only [src,Fin.addCases_left] using ag i
    · simpa only [src,Fin.addCases_right] using bg
  have de (i j : Fin (r+b)) :
      axisDefect (E t) i j=axisDefect (W t) (p (Fin.castAdd f i)) (p (Fin.castAdd f j)) := by
    by_cases h : i=j
    · subst j;simp [E,axisDefect]
    · have E' : p (Fin.castAdd f i)≠p (Fin.castAdd f j) := by
        intro wu
        exact h (Fin.ext (congrArg (fun i : Fin ((r+b)+f)=>i.val) (pi _ _ wu)))
      simp [E,axisDefect,h,E']
  have point := second_balance_union_row_budget EA EB XA Y ρ (α t) (θ t) (fun i=>N t (A i))
    (rW t) (s t) (LA t) H Q S G K (rP t) (le_of_lt (sP t)) (LA0 t) H0 Q0 S0 G0
    (αP t) (fun _=>centroid_raw_profile_nonneg _) (fun i=>(θB t i).1) (fun i=>(θB t i).2) (bal t)
    (fun i=>cap t _ _ (ag i) bg (Ne.symm (Bd i)))
    (fun i j=>by rw [←EE,de];have P := gc t (p (triA i)) (p (triA j));rwa [Ao,Ao] at P)
    (fun i j=>by rw [←EE,de];exact same0 t _ _ ((Bo i).trans (Bo j).symm))
    (fun i j=>by rw [←EE,de];have P := gs t (p (triA i)) (p (triB j)) (by rw [Ao,Bo];exact Ne.symm (Bd _));rwa [Ao,Bo] at P)
    (fun i j=>by rw [←EE,de];have P := gs t (p (triB j)) (p (triA i)) (by rw [Ao,Bo];exact Bd _);rwa [Ao,Bo,dot_comm (Z t B)] at P)
    (fun i j=>by
      have U := xc t (A j) (ag j) (p (triA i))
      rw [Ao,dot_comm (Z t (A j))] at U
      change realAbs (dot (W t (p (triA i))) (Z t (A j)))≤(Q*s t)*N t (A (ρ i))*N t (A j)
      change realAbs (dot (W t (p (triA i))) (Z t (A j)))≤(Q*s t)*N t (A j)*N t (A (ρ i)) at U
      grind only)
    (fun i=>by have P := xs t (p (triA i)) B bg (by rw [Ao];exact Ne.symm (Bd _));rwa [Ao] at P)
    (fun i j=>by have P := xs t (p (triB i)) (A j) (ag j) (by rw [Bo];exact Bd _);rwa [Bo,dot_comm (Z t B)] at P)
    (fun i=>own0 t (p (triB i)) B bg (Bo i))
  let L := fun j=>coordinates XA (θ t) j+rW t*Y j
  let w := fun i : Fin (r+b)=>Fin.addCases (motive:=fun _=>R) (m:=r) (n:=b) (fun i=>θ t (ρ i)) (fun _=>rW t) i
  have we i : w i=(1+rW t)*γ t (ρ' i) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simp only [w,ρ',Fin.addCases_left];have T:=γA t (ρ i);grind only
    · simp only [w,ρ',Fin.addCases_right];have T:=γB t;grind only
  have Le j : L j=(1+rW t)*U t j := by
    unfold U L coordinates
    rw [←AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
    simp only [src,Fin.addCases_left,Fin.addCases_right]
    have Q : (fun i : Fin 2=>(1+rW t)*(γ t (Fin.castAdd 1 i)*Z t (A i) j))=
       (fun i=>θ t i*Z t (A i) j) := by
      funext i
      calc
        _=(γ t (Fin.castAdd 1 i)*(1+rW t))*Z t (A i) j := by grind only
        _=_ := by rw [γA]
    have N1 : finSum (fun i : Fin 1=>(1+rW t)*(γ t (Fin.natAdd 2 i)*Z t B j))=
        (1+rW t)*(γ t 2*Z t B j) := by
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [Q,N1]
    have R' := γB t
    change _=finSum _+(1+rW t)*(γ t 2*Y j)
    grind only
  have ph i : s t*realAbs (dot (E t i) L)≤M t*w i := by
    rw [EE]
    exact point.2 i
  have pd i : finSum (fun j=>realAbs (axisDefect (E t) i j)*w j)≤η t*w i := by
    rw [EE]
    exact point.1 i
  have tr : 0<1+rW t := by have J := rP t;grind only
  obtain ⟨score,ext⟩ := second_normalized_union_transfer (E t) (hE t) (fun i=>Z t (src i))
    (γ t) ρ' L w (1+rW t) (s t) (M t) (η t) G S K tr (sP t) (M0 t) G0 S0
    (γP t) (γm t) we Le ph cut pd
  refine ⟨?_,?_⟩
  · intro D Dg da db
    exact score (Z t D) (fun i=>cap t _ _ (Xgood i) Dg (by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [src,Fin.addCases_left] using Ne.symm (da i)
      · simpa only [src,Fin.addCases_right] using Ne.symm db))
      (fun i=>by
        have C := xs t (p (Fin.castAdd f i)) D Dg (by
          rw [owner]
          refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) (ρ' i)
          · simpa only [src,Fin.addCases_left] using Ne.symm (da i)
          · simpa only [src,Fin.addCases_right] using Ne.symm db)
        rwa [owner] at C)
  · intro i da db
    have ownNe j : o i≠src j := by
      refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun j=>?_) j
      · simpa only [src,Fin.addCases_left] using da j
      · simpa only [src,Fin.addCases_right] using db
    exact ext (Z t (o i)) (W t i)
      (fun j=>cap t _ _ (Xgood j) (og i) (Ne.symm (ownNe j)))
      (fun j=>by
        have C := xs t i (src j) (Xgood j) (ownNe j)
        rwa [dot_comm (Z t (o i))] at C)
      (fun j=>by
        have a : i≠p (Fin.castAdd f j) := fun E=>ownNe (ρ' j) ((congrArg o E).trans (owner j))
        have C := gs t i (p (Fin.castAdd f j)) (by rw [owner];exact ownNe _)
        rw [owner,dot_comm (Z t (o i))] at C
        have F : axisDefect (W t) i (p (Fin.castAdd f j))= -(dot (W t i) (E t j)) := by
          unfold axisDefect E;rw [ite_eq_right a];grind only
        rw [F] at C
        have J : realAbs (-(dot (W t i) (E t j)))=realAbs (dot (W t i) (E t j)) := by
          unfold realAbs;split <;> split <;> grind only
        rwa [J] at C)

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
