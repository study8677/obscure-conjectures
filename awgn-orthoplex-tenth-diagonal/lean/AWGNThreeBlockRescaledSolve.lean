import AWGNRowRescaledGramSolve
import AWGNWeightedPairSiteSlack
import AWGNSecondPhysicalRowBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

private theorem triMulDiv (x a : R) (ap : 0<a) : (x/a)*a=x := div_mul_cancel (by grind only)

private theorem triDivPos (x a : R) (xp : 0<x) (ap : 0<a) : 0<x/a := by
  have M := mul_pos xp (inverse_positive_of_positive _ ap)
  grind only

private theorem triSame (ni nj ai aj M L P h c e : R)
    (ni0 : 0≤ni) (nj0 : 0≤nj) (ap : 0<ai) (bp : 0<aj) (Mp : 0<M)
    (h0 : 0≤h) (njL : nj≤L*aj) (Pa : ai*ni≤P)
    (eH : e≤h*ni*nj) (sm : h*P*L≤c) : e*(M/aj)≤c*(M/ai) := by
  have na : 0≤L := by
    by_cases H : 0≤L
    · exact H
    · have K := mul_pos (show 0< -L by grind only) bp
      grind only
  have ea := triMulDiv M ai ap
  have eb := triMulDiv M aj bp
  have pos := le_of_lt (triDivPos M aj Mp bp)
  have C1 := mul_le_mul_of_nonneg_right eH pos
  have C2 := mul_le_mul_of_nonneg_left njL (mul_nonneg h0 ni0)
  have C3 := mul_le_mul_of_nonneg_right C2 pos
  have C4 := mul_le_mul_of_nonneg_right Pa (mul_nonneg h0 na)
  apply positive_scale_le_cancel ap
  calc
    _≤ai*((h*ni*nj)*(M/aj)) := mul_le_mul_of_nonneg_left C1 (le_of_lt ap)
    _≤ai*((h*ni*(L*aj))*(M/aj)) := mul_le_mul_of_nonneg_left C3 (le_of_lt ap)
    _=(h*(ai*ni)*L)*M := by grind only
    _≤(h*P*L)*M := by
      have H := mul_le_mul_of_nonneg_right C4 (le_of_lt Mp)
      grind only
    _≤c*M := mul_le_mul_of_nonneg_right sm (le_of_lt Mp)
    _=_ := by grind only

private theorem triAcross (ai aj MA MB g c e : R) (ap : 0<ai) (bp : 0<aj) (MBp : 0<MB)
    (H : e*(ai*aj)≤g) (J : g*MB≤c*MA*(aj*aj)) :
    e*(MB/aj)≤c*(MA/ai) := by
  have ea := triMulDiv MA ai ap
  have eb := triMulDiv MB aj bp
  have H' := mul_le_mul_of_nonneg_right H (le_of_lt MBp)
  apply positive_scale_le_cancel (mul_pos ap (mul_pos bp bp))
  calc
    _=(e*(ai*aj))*MB := by grind only
    _≤g*MB := H'
    _≤c*MA*(aj*aj) := J
    _=_ := by grind only

private theorem triHeavyFree (ni nj ai M MF P F h c e : R) (ap : 0<ai) (MFp : 0<MF)
    (ni0 : 0≤ni) (F0 : 0≤F) (h0 : 0≤h) (Pa : ai*ni≤P) (njF : nj≤F)
    (eH : e≤h*ni*nj) (H : h*P*F*MF≤c*M) :
    e*MF≤c*(M/ai) := by
  have E := triMulDiv M ai ap
  have Q := mul_le_mul_of_nonneg_right eH (le_of_lt MFp)
  have B := mul_le_mul_of_nonneg_left njF (mul_nonneg h0 ni0)
  have J := mul_le_mul_of_nonneg_right B (le_of_lt MFp)
  have C := mul_le_mul_of_nonneg_left Pa (mul_nonneg (mul_nonneg h0 F0) (le_of_lt MFp))
  apply positive_scale_le_cancel ap
  calc
    _≤ai*((h*ni*nj)*MF) := mul_le_mul_of_nonneg_left Q (le_of_lt ap)
    _≤ai*((h*ni*F)*MF) := mul_le_mul_of_nonneg_left J (le_of_lt ap)
    _≤h*P*F*MF := by grind only
    _≤c*M := H
    _=_ := by grind only

private theorem triFreeHeavy (ni nj aj M MF L F h c e : R) (ap : 0<aj) (Mp : 0<M)
    (nj0 : 0≤nj) (h0 : 0≤h) (F0 : 0≤F) (niF : ni≤F) (njL : nj≤L*aj)
    (eH : e≤h*ni*nj) (H : h*F*L*M≤c*MF) :
    e*(M/aj)≤c*MF := by
  have D := triMulDiv M aj ap
  have Q := mul_le_mul_of_nonneg_right eH (le_of_lt (triDivPos M aj Mp ap))
  have L1 := mul_le_mul_of_nonneg_right niF (mul_nonneg h0 nj0)
  have L2 := mul_le_mul_of_nonneg_left njL (mul_nonneg h0 F0)
  calc
    _≤(h*ni*nj)*(M/aj) := Q
    _≤(h*F*nj)*(M/aj) := by
      have H := mul_le_mul_of_nonneg_right L1 (le_of_lt (triDivPos M aj Mp ap))
      grind only
    _≤(h*F*(L*aj))*(M/aj) := mul_le_mul_of_nonneg_right L2 (le_of_lt (triDivPos M aj Mp ap))
    _=h*F*L*M := by grind only
    _≤c*MF := H

set_option maxHeartbeats 2700000 in
/-- A separate positive scale for each heavy owner group and the bounded
free rows. The off-diagonal hypotheses are in the original coordinates. -/
theorem three_block_rescaled_gram_solve {a b f : Nat}
    (α : Fin a→R) (β : Fin b→R) (N z rhs : Fin ((a+b)+f)→R)
    (E : Fin ((a+b)+f)→Fin ((a+b)+f)→R)
    (MA MB MF LA LB PA PB F h g c k : R)
    (αp : ∀ i,0<α i) (βp : ∀ j,0<β j) (Np : ∀ i,0≤N i)
    (MAp : 0<MA) (MBp : 0<MB) (MFp : 0<MF) (F0 : 0≤F)
    (h0 : 0≤h) (_g0 : 0≤g) (c0 : 0≤c) (k0 : 0≤k)
    (suf : c*(((a+b)+f:Nat):R)≤1/2)
    (Aupper : ∀ i,N (triA i)≤LA*α i) (Bupper : ∀ j,N (triB j)≤LB*β j)
    (Amean : ∀ i,α i*N (triA i)≤PA) (Bmean : ∀ j,β j*N (triB j)≤PB)
    (Fupper : ∀ i,N (triF i)≤F)
    (coarse : ∀ i j,realAbs (E i j)≤h*N i*N j)
    (ABsharp : ∀ i j,realAbs (E (triA i) (triB j))*(α i*β j)≤g)
    (BAsharp : ∀ i j,realAbs (E (triB j) (triA i))*(α i*β j)≤g)
    (AAsmall : h*PA*LA≤c) (BBsmall : h*PB*LB≤c)
    (ABsmall : ∀ j,g*MB≤c*MA*(β j*β j)) (BAsmall : ∀ i,g*MA≤c*MB*(α i*α i))
    (AFsmall : h*PA*F*MF≤c*MA) (BFsmall : h*PB*F*MF≤c*MB)
    (FAsmall : h*F*LA*MA≤c*MF) (FBsmall : h*F*LB*MB≤c*MF)
    (FFsmall : h*F*F≤c)
    (rhsA : ∀ i,realAbs (rhs (triA i))≤k*(MA/α i))
    (rhsB : ∀ i,realAbs (rhs (triB i))≤k*(MB/β i))
    (rhsF : ∀ i,realAbs (rhs (triF i))≤k*MF)
    (sys : ∀ i,z i=rhs i+finSum (fun j=>E i j*z j)) :
    (∀ i,realAbs (z (triA i))≤2*k*(MA/α i)) ∧
    (∀ i,realAbs (z (triB i))≤2*k*(MB/β i)) ∧
    (∀ i,realAbs (z (triF i))≤2*k*MF) := by
  let C : Fin ((a+b)+f)→R := Fin.addCases (Fin.addCases (fun i=>MA/α i) (fun j=>MB/β j)) (fun _ : Fin f=>MF)
  have ca i : C (triA i)=MA/α i := by simp [C,triA]
  have cb j : C (triB j)=MB/β j := by simp [C,triB]
  have cf j : C (triF j)=MF := by simp [C,triF]
  have each {P : Fin ((a+b)+f)→Prop}
      (A : ∀ i,P (triA i)) (B : ∀ j,P (triB j)) (F : ∀ j,P (triF j)) : ∀ i,P i := by
    intro i
    refine Fin.addCases (m:=a+b) (n:=f) (fun i=>?_) F i
    exact Fin.addCases (m:=a) (n:=b) A B i
  have cp : ∀ i,0<C i := each (fun i=>by rw [ca];exact triDivPos _ _ MAp (αp i))
    (fun j=>by rw [cb];exact triDivPos _ _ MBp (βp j)) (fun j=>by rw [cf];exact MFp)
  have G : ∀ i j,realAbs (E i j)*C j≤c*C i := by
    refine each ?_ ?_ ?_
    · intro i
      refine each ?_ ?_ ?_
      · intro j;rw [ca,ca];exact triSame _ _ _ _ _ _ _ _ _ _ (Np _) (Np _) (αp i) (αp j) MAp h0
          (Aupper j) (Amean i) (coarse _ _) AAsmall
      · intro j;rw [ca,cb];exact triAcross _ _ _ _ _ _ _ (αp i) (βp j) MBp (ABsharp i j) (ABsmall j)
      · intro j;rw [ca,cf];exact triHeavyFree _ _ _ _ _ _ _ _ _ _ (αp i) MFp (Np _) F0 h0 (Amean i)
          (Fupper j) (coarse _ _) AFsmall
    · intro i
      refine each ?_ ?_ ?_
      · intro j
        rw [cb,ca]
        have E' : realAbs (E (triB i) (triA j))*(β i*α j)≤g := by
          have H := BAsharp j i
          grind only
        exact triAcross _ _ _ _ _ _ _ (βp i) (αp j) MAp E' (BAsmall j)
      · intro j;rw [cb,cb];exact triSame _ _ _ _ _ _ _ _ _ _ (Np _) (Np _) (βp i) (βp j) MBp h0
          (Bupper j) (Bmean i) (coarse _ _) BBsmall
      · intro j;rw [cb,cf];exact triHeavyFree _ _ _ _ _ _ _ _ _ _ (βp i) MFp (Np _) F0 h0 (Bmean i)
          (Fupper j) (coarse _ _) BFsmall
    · intro i
      refine each ?_ ?_ ?_
      · intro j;rw [cf,ca];exact triFreeHeavy _ _ _ _ _ _ _ _ _ _ (αp j) MAp (Np _) h0 F0
          (Fupper i) (Aupper j) (coarse _ _) FAsmall
      · intro j;rw [cf,cb];exact triFreeHeavy _ _ _ _ _ _ _ _ _ _ (βp j) MBp (Np _) h0 F0
          (Fupper i) (Bupper j) (coarse _ _) FBsmall
      · intro j
        rw [cf,cf]
        have Eh := coarse (triF i) (triF j)
        have P := mul_le_mul_of_nonneg_right (Fupper i) (mul_nonneg h0 (Np (triF j)))
        have Q := mul_le_mul_of_nonneg_left (Fupper j) (mul_nonneg h0 F0)
        exact mul_le_mul_of_nonneg_right (show realAbs (E (triF i) (triF j))≤c by grind only) (le_of_lt MFp)
  have Rh : ∀ i,realAbs (rhs i)≤k*C i := each (fun i=>by rw [ca];exact rhsA i)
    (fun j=>by rw [cb];exact rhsB j) (fun j=>by rw [cf];exact rhsF j)
  have Sol := row_rescaled_gram_solve_preserves_profile C z rhs E c k cp c0 k0 suf G Rh sys
  exact ⟨fun i=>by simpa only [ca] using Sol (triA i),fun j=>by simpa only [cb] using Sol (triB j),
    fun j=>by simpa only [cf] using Sol (triF j)⟩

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
