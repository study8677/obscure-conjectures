import FixedRootTables
import EvenOrbit

namespace A401089.EvenSemanticLink
open Lean.Grind RootCharacterSum PolynomialFrobenius FixedRootTables
open PentagonEvenOrbit
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem even_power_check20 : ∀ j : Fin 20,
    (pows 1)[j.val]! = packedPower true 1 j.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem even_power_check60 : ∀ j : Fin 60,
    (pows 3)[j.val]! = packedPower true 3 j.val := by decide +kernel

theorem even_power_check (D j : Nat) (hD : D=1 ∨ D=3) (hj : j<20*D) :
    (pows D)[j]! = packedPower true D j := by
  rcases hD with rfl | rfl
  · exact even_power_check20 ⟨j,hj⟩
  · exact even_power_check60 ⟨j,hj⟩

theorem even_rows (D k : Nat) (hD : D=1 ∨ D=3) (hk : k<5) :
    packedAgrees D k=true := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hD with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl | rfl
  · exact packedVals1_0
  · exact packedVals1_1
  · exact packedVals1_2
  · exact packedVals1_3
  · exact packedVals1_4
  · exact packedVals3_0
  · exact packedVals3_1
  · exact packedVals3_2
  · exact packedVals3_3
  · exact packedVals3_4

theorem even_packed_eq (D k e : Nat) (hD : D=1 ∨ D=3) (hk : k<5) (he : e<10*D) :
    v (vals D) k e=packedPair true D (k,e) := by
  have h := even_rows D k hD hk
  unfold packedAgrees at h
  have hh := List.all_eq_true.mp h e (List.mem_range.mpr he)
  have hEq : v (vals D) k e=val D (pows D) k e := beq_iff_eq.mp hh
  have hM : 0<20*D := by omega
  rw [hEq]
  unfold val packedPair pairedPowers
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,rootOrder,weight,ite_true]
  rw [even_power_check _ _ hD (Nat.mod_lt _ hM),even_power_check _ _ hD (Nat.mod_lt _ hM)]

def evenSum (D : Nat) (x : A) (ps : List (Nat×Nat)) : A :=
  sumR (ps.flatMap (pairedPowers true D)) (fun j => x^j)

theorem evenSum_packed (D : Nat) (hD : D=1 ∨ D=3) (x : A) (hx : IsExactRoot x (20*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ps : List (Nat×Nat)) (hp : ps.length≤5) (hB : ∀ t∈ps, t.1<5 ∧ t.2<10*D) :
    (ps.map (fun t => v (vals D) t.1 t.2)).sum=0 ↔ evenSum D x ps=0 := by
  have hEq : (ps.map (fun t => v (vals D) t.1 t.2))=ps.map (packedPair true D) := by
    apply List.map_congr_left
    intro t ht
    exact even_packed_eq D t.1 t.2 hD (hB t ht).1 (hB t ht).2
  rw [hEq]
  exact packedPairs_zero_iff true D hD x hx hInt dom ps hp


def harmonic (x : A) (D k e : Nat) : A :=
  (x^(8*D))^k*(x^e+x^(20*D-e))

theorem evenSum_cons (D : Nat) (x : A) (h : x^(20*D)=1) (k e : Nat) (he : e≤20*D)
    (ps : List (Nat×Nat)) : evenSum D x ((k,e)::ps)=harmonic x D k e+evenSum D x ps := by
  let m := 20*D
  let a := 8*D*k
  change x^((a+e)%m)+(x^((a+m-e)%m)+evenSum D x ps)=_
  have hh : a+m-e=a+(m-e) := by omega
  rw [← root_exponent x m _ h,← root_exponent x m _ h,hh,Semiring.pow_add,Semiring.pow_add]
  unfold harmonic
  rw [pow_power]
  grind

theorem harmonic_shift (x : A) (D k l c e : Nat) (hx : x^(20*D)=1)
    (hk : k+4=l+5*c) :
    harmonic x D l e=(x^(8*D))^4*harmonic x D k e := by
  let w := x^(8*D)
  have hW : w^5=1 := by
    unfold w
    rw [pow_power,show 8*D*5=(20*D)*2 by omega,← pow_power,hx,Semiring.one_pow]
  have hp : w^k*w^4=w^l := by
    rw [← Semiring.pow_add,hk,Semiring.pow_add,← pow_power,hW,Semiring.one_pow,Semiring.mul_one]
  change w^l*(x^e+x^(20*D-e))=w^4*(w^k*(x^e+x^(20*D-e)))
  rw [← hp]
  grind

theorem root_inverse_power (x : A) (m k : Nat) (hm : 0<m) (hk : k≤m) (hx : x^m=1) :
    (x^(m-1))^k=x^(m-k) := by
  apply TreeReduction.root_left_cancel x _ _ m k hm hx
  have he : k+(m-1)*k=m*k := by
    have hh : (1+(m-1))*k=m*k := by rw [show 1+(m-1)=m by omega]
    rwa [Nat.add_mul,Nat.one_mul] at hh
  rw [pow_power,← Semiring.pow_add,he,← pow_power,hx,Semiring.one_pow,← Semiring.pow_add,
    show k+(m-k)=m by omega,hx]

theorem harmonic_reverse (x : A) (D k e : Nat) (hD : 0<D) (hx : x^(20*D)=1)
    (hk : k<5) (he : e≤20*D) :
    harmonic (x^(20*D-1)) D k e=harmonic x D ((5-k)%5) e := by
  let m := 20*D
  let z := x^(m-1)
  let w := x^(8*D)
  have hm : 0<m := by omega
  have hW : w^5=1 := by
    unfold w
    rw [pow_power,show 8*D*5=(20*D)*2 by omega,← pow_power,hx,Semiring.one_pow]
  have hv1 : z^e=x^(m-e) := root_inverse_power x m e hm he hx
  have hv2 : z^(m-e)=x^e := by
    rw [root_inverse_power x m (m-e) hm (Nat.sub_le _ _) hx,show m-(m-e)=e by omega]
  have hW' : (z^(8*D))^k=w^((5-k)%5) := by
    apply TreeReduction.root_left_cancel x _ _ m (8*D*k) hm hx
    have hm1 : 8*D≤m := by omega
    have hc : x^(8*D)*z^(8*D)=1 := by
      rw [root_inverse_power x m (8*D) hm hm1 hx,← Semiring.pow_add,
        show 8*D+(m-8*D)=m by omega,hx]
    have f1 : x^(8*D*k)*(z^(8*D))^k=1 := by
      rw [← pow_power,← CommSemiring.mul_pow,hc,Semiring.one_pow]
    have f2 : x^(8*D*k)*w^((5-k)%5)=1 := by
      change x^(8*D*k)*w^((5-k)%5)=1
      rw [← pow_power,← root_exponent w 5 (5-k) hW,
        ← Semiring.pow_add,show k+(5-k)=5 by omega,hW]
    exact f1.trans f2.symm
  change (z^(8*D))^k*(z^e+z^(m-e))=w^((5-k)%5)*(x^e+x^(m-e))
  rw [hW',hv1,hv2]
  grind

theorem evenSum_reverse_zero (x : A) (D : Nat) (hD : 0<D) (hx : IsExactRoot x (20*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ps : List (Nat×Nat)) (hB : ∀ t∈ps, t.1<5 ∧ t.2≤20*D)
    (hZ : evenSum D x ps=0) :
    evenSum D x (ps.map (fun t => ((5-t.1)%5,t.2)))=0 := by
  let m := 20*D
  let z := x^(m-1)
  let terms := ps.flatMap (pairedPowers true D)
  have hm : 1<m := by omega
  have hc : Nat.Coprime (m-1) m := by
    change Nat.gcd (m-1) m=1
    conv => lhs; arg 2; rw [show m=1+(m-1) by omega]
    rw [show 1+(m-1)=1+1*(m-1) by omega,Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
  have hT (j : Nat) (hj : j∈terms) : j<m := by
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hj
    simp only [pairedPowers,List.mem_cons,List.not_mem_nil,or_false] at ht
    have hm0 : 0<20*D := by omega
    rcases ht with rfl | rfl <;> exact Nat.mod_lt _ hm0
  let c := TreeReduction.coefficientsOf terms
  have hu := TreeReduction.coefficientsOf_upper terms m hT
  have hC : PrimitivePolynomial.ZeroAt x c := ⟨m,hu,by
    rw [TreeReduction.horner_coefficientsOf x terms m hT]; exact hZ⟩
  have hRv := coprime_root_transfer x m (by omega) hx.1 hInt dom (m-1) (by omega) hc c hC
  have hVal := zeroAt_bound z c m hu hRv
  change PrimitivePolynomial.horner z (TreeReduction.coefficientsOf terms) m=0 at hVal
  rw [TreeReduction.horner_coefficientsOf z terms m hT] at hVal
  have hz : z^m=1 := by unfold z; rw [pow_swap,hx.1,Semiring.one_pow]
  have hEq (ps : List (Nat×Nat)) (hb : ∀ t∈ps, t.1<5 ∧ t.2≤20*D) :
      evenSum D z ps=evenSum D x (ps.map (fun t => ((5-t.1)%5,t.2))) := by
    induction ps with
    | nil => rfl
    | cons t ts ih =>
      have hP := hb t List.mem_cons_self
      have hTail := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))
      change evenSum D z ((t.1,t.2)::ts)=
        evenSum D x (((5-t.1)%5,t.2)::ts.map (fun t => ((5-t.1)%5,t.2)))
      rw [evenSum_cons D z hz _ _ hP.2,evenSum_cons D x hx.1 _ _ hP.2,
        harmonic_reverse x D t.1 t.2 hD hx.1 hP.1 hP.2,hTail]
  rw [← hEq ps hB]
  exact hVal


theorem evenSum_shift_zero (x : A) (D : Nat) (hx : x^(20*D)=1)
    (ps : List (Nat×Nat)) (hB : ∀ t∈ps, t.2≤20*D) (hZ : evenSum D x ps=0) :
    evenSum D x (ps.map (fun t => ((t.1+4)%5,t.2)))=0 := by
  have hEq (ps : List (Nat×Nat)) (hB : ∀ t∈ps, t.2≤20*D) :
      evenSum D x (ps.map (fun t => ((t.1+4)%5,t.2)))=(x^(8*D))^4*evenSum D x ps := by
    induction ps with
    | nil =>
      change (0:A)=(x^(8*D))^4*0
      rw [Semiring.mul_zero]
    | cons t ts ih =>
      have hP := hB t List.mem_cons_self
      have hh := Nat.mod_add_div (t.1+4) 5
      change evenSum D x (((t.1+4)%5,t.2)::ts.map (fun t => ((t.1+4)%5,t.2)))=
        (x^(8*D))^4*evenSum D x ((t.1,t.2)::ts)
      rw [evenSum_cons D x hx _ _ hP,evenSum_cons D x hx _ _ hP,
        harmonic_shift x D t.1 ((t.1+4)%5) ((t.1+4)/5) t.2 hx hh.symm,
        ih (fun t ht => hB t (List.mem_cons_of_mem _ ht))]
      grind
  rw [hEq ps hB,hZ,Semiring.mul_zero]

theorem even_orbit_root_link (D a b c d e : Nat) (hD : D=1 ∨ D=3)
    (x : A) (hx : IsExactRoot x (20*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ha : a∈domain D) (hb : b∈domain D) (hc : c∈domain D) (hd : d∈domain D) (he : e∈domain D)
    (hf : evenSum D x [(0,a),(1,b),(2,c),(3,d),(4,e)]=0)
    (hm : evenSum D x [(0,a),(0,b),(0,c),(0,d),(0,e)]≠0)
    (hGeom : contained D a b c d e=true) (hNon : ¬(a=b ∧ a=c ∧ a=d ∧ a=e))
    (hNotGeneric : [a,b,c,d,e]∉generic D) :
    [a,b,c,d,e]∈expected D := by
  have hDp : 0<D := by omega
  have ab := (domain_bounds ha).2
  have bb := (domain_bounds hb).2
  have cb := (domain_bounds hc).2
  have db := (domain_bounds hd).2
  have eb := (domain_bounds he).2
  let L : List (Nat×Nat) := [(0,a),(1,b),(2,c),(3,d),(4,e)]
  let Cj : List (Nat×Nat) := [(0,a),(4,b),(3,c),(2,d),(1,e)]
  let S : List (Nat×Nat) := [(4,a),(0,b),(1,c),(2,d),(3,e)]
  let CS : List (Nat×Nat) := [(1,a),(0,b),(4,c),(3,d),(2,e)]
  have bd (t : Nat×Nat) (h : t∈L) : t.1<5 ∧ t.2≤20*D := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have fC : evenSum D x Cj=0 := by
    simpa [Cj,L] using evenSum_reverse_zero x D hDp hx hInt dom L bd hf
  have fS : evenSum D x S=0 := by
    simpa [S,L] using evenSum_shift_zero x D hx.1 L (fun t ht => (bd t ht).2) hf
  have bs (t : Nat×Nat) (h : t∈S) : t.1<5 ∧ t.2≤20*D := by
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have fCS : evenSum D x CS=0 := by
    simpa [CS,S] using evenSum_reverse_zero x D hDp hx hInt dom S bs fS
  have hBounds (t : Nat×Nat) (hh : t∈L ∨ t∈Cj ∨ t∈S ∨ t∈CS ∨
      t∈([(0,a),(0,b),(0,c),(0,d),(0,e)] : List (Nat×Nat))) :
      t.1<5 ∧ t.2<10*D := by
    simp only [L,Cj,S,CS,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with hh | hh | hh | hh | hh <;>
      rcases hh with rfl | rfl | rfl | rfl | rfl <;> simp [ab,bb,cb,db,eb]
  have f (ps : List (Nat×Nat)) (hp : ps.length≤5) (hb : ∀ t∈ps,t.1<5 ∧ t.2<10*D) :
      (ps.map (fun t => v (vals D) t.1 t.2)).sum=0 ↔ evenSum D x ps=0 :=
    evenSum_packed D hD x hx hInt dom ps hp hb
  have z1 := (f L (by simp [L]) (fun t ht => hBounds t (Or.inl ht))).mpr hf
  have z2 := (f Cj (by simp [Cj]) (fun t ht => hBounds t (Or.inr (Or.inl ht)))).mpr fC
  have z3 := (f S (by simp [S]) (fun t ht => hBounds t (Or.inr (Or.inr (Or.inl ht))))).mpr fS
  have z4 := (f CS (by simp [CS]) (fun t ht => hBounds t (Or.inr (Or.inr (Or.inr (Or.inl ht)))))).mpr fCS
  have hm' : mean (vals D) a b c d e≠0 := by
    intro h
    apply hm
    apply (f [(0,a),(0,b),(0,c),(0,d),(0,e)] (by simp) (fun t ht => hBounds t (Or.inr (Or.inr
      (Or.inr (Or.inr ht)))))).mp
    simpa [mean,Int.add_assoc] using h
  have hExtra : isExtra D (vals D) [a,b,c,d,e]=true := by
    simp [isExtra,hGeom,hm',hNotGeneric, Bool.and_eq_true]
    omega
  apply exceptional_membership hD ha hb hc hd he
  · simpa [L,four,Int.add_assoc] using z1
  · simpa [Cj,fourConj,Int.add_assoc] using z2
  · simpa [S,fourShift,Int.add_assoc] using z3
  · simpa [CS,fourConjShift,Int.add_assoc] using z4
  · exact hExtra

end A401089.EvenSemanticLink
