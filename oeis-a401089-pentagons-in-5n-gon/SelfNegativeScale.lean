import PentagonResidues
import FixedRootTables

namespace A401089.SelfNegativeScale
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction
open PentagonResidues FixedRootTables
attribute [local instance] Ring.intCast Semiring.natCast

theorem self_negative_residue (q v : Nat) (hq : 0<q)
    (hv : ((v%q)+(v%q))%q=0) : v%q=0 ∨ (v%q)+(v%q)=q := by
  let r := v%q
  have hr : r<q := Nat.mod_lt v hq
  change (r+r)%q=0 at hv
  change r=0 ∨ r+r=q
  by_cases hh : r+r<q
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have hs : r+r=(r+r-q)+q := by omega
    have he : r+r-q<q := by omega
    conv at hv => lhs; rw [hs,Nat.add_mod_right,Nat.mod_eq_of_lt he]
    omega

theorem self_negative_odd_dvd (q v : Nat) (hq : 0<q) (hOdd : q%2=1)
    (hv : ((v%q)+(v%q))%q=0) : q∣v := by
  rcases self_negative_residue q v hq hv with h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · omega

theorem self_negative_even_dvd (b v : Nat) (hb : 0<b)
    (hv : ((v%(2*b))+(v%(2*b)))%(2*b)=0) : b∣v := by
  have hh := self_negative_residue (2*b) v (by omega) hv
  have hd : b∣2*b := Nat.dvd_mul_left _ _
  rcases hh with r | r
  · exact Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero r)
  · have h : v%(2*b)=b := by omega
    have he := Nat.mod_mod_of_dvd v hd
    rw [h,Nat.mod_self] at he
    exact Nat.dvd_of_mod_eq_zero he.symm

theorem plusExp_scale (b n : Nat) (u : Nat → Nat) (k : Nat) :
    plusExp (b*n) (fun j => b*u j) k=b*plusExp n u k := by
  unfold plusExp
  rw [show 4*(b*n)*k+b*u k=b*(4*n*k+u k) by grind,
    show 10*(b*n)=b*(10*n) by grind,Nat.mul_mod_mul_left]

theorem minusExp_scale (b n : Nat) (u : Nat → Nat) (k : Nat) :
    minusExp (b*n) (fun j => b*u j) k=b*minusExp n u k := by
  unfold minusExp
  rw [show 10*(b*n)=b*(10*n) by grind,← Nat.mul_sub_left_distrib,
    show 4*(b*n)*k+b*(10*n-u k)=b*(4*n*k+(10*n-u k)) by grind,Nat.mul_mod_mul_left]

theorem rawTerms_scale (b n : Nat) (u : Nat → Nat) :
    rawTerms (b*n) (fun j => b*u j)=(rawTerms n u).map (b*·) := by
  unfold rawTerms pairedTerms
  simp only [List.flatMap_map,List.map_flatMap]
  congr 1; funext k

  simp [plusExp_scale,minusExp_scale]

theorem rawSum_scale {A : Type} [CommRing A] (z : A) (b n : Nat) (u : Nat→Nat) :
    sumR (rawTerms (b*n) (fun j => b*u j)) (fun j => z^j)=
      sumR (rawTerms n u) (fun j => (z^b)^j) := by
  rw [rawTerms_scale,sumR_map]
  apply sumR_congr
  intro k _

  rw [pow_power]

theorem rawTerms_congr (n : Nat) (u v : Nat→Nat) (h : ∀ k, k<5 → u k=v k) :
    rawTerms n u=rawTerms n v := by
  unfold rawTerms
  congr 1
  apply List.map_congr_left
  intro k hk
  simp [plusExp,minusExp,h k (List.mem_range.mp hk)]

theorem self_negative_scaling {A : Type} [CommRing A] (z : A) (b m n : Nat)
    (hb : 0<b) (hF : n=b*m) (hz : IsExactRoot z (10*n))
    (e : Nat→Nat) (hDiv : ∀ k, k<5 → b∣e k) (hBound : ∀ k, k<5 → 0<e k ∧ e k<5*n) :
    let u := fun k => e k/b
    IsExactRoot (z^b) (10*m) ∧
      (∀ k, k<5 → 0<u k ∧ u k<5*m) ∧
      sumR (rawTerms n e) (fun j => z^j)=sumR (rawTerms m u) (fun j => (z^b)^j) := by
  let u := fun k => e k/b
  have hN : 10*n=b*(10*m) := by rw [hF]; grind
  have hPow := root_power_block z b (10*m) hb (hN ▸ hz)
  have hEq (k : Nat) (hk : k<5) : e k=b*u k := by
    have h := Nat.div_mul_cancel (hDiv k hk)
    rw [Nat.mul_comm]
    exact h.symm
  refine ⟨hPow,?_,?_⟩
  · intro k hk
    have hh := hBound k hk
    have hU : 0<u k := by
      by_cases hz : u k=0
      · rw [hEq k hk,hz,Nat.mul_zero] at hh
        omega
      · omega
    have hLast : u k<5*m := by
      apply Nat.lt_of_mul_lt_mul_left
      rw [← hEq k hk,show b*(5*m)=5*n by rw [hF]; grind]
      exact hh.2
    exact ⟨hU,hLast⟩
  · rw [rawTerms_congr n e (fun k => b*u k) hEq,hF,rawSum_scale]


def variant (p : Bool) (D : Nat) := if p then 2*D else D

theorem fixedOrder_eq (p : Bool) (D : Nat) : 10*(variant p D)=rootOrder p D := by
  cases p <;> simp [variant,rootOrder] <;> omega

theorem fixedWeight_eq (p : Bool) (D : Nat) : 4*(variant p D)=weight p D := by
  cases p <;> simp [variant,weight] <;> omega

theorem rawTerms_fixed (p : Bool) (D : Nat) (u : Nat → Nat)
    (h : ∀ k, k<5 → u k≤rootOrder p D) :
    rawTerms (variant p D) u =
      ([(0,u 0),(1,u 1),(2,u 2),(3,u 3),(4,u 4)] : List (Nat×Nat)).flatMap (pairedPowers p D) := by
  have hd : ([(0,u 0),(1,u 1),(2,u 2),(3,u 3),(4,u 4)] : List (Nat×Nat))=
      (List.range 5).map (fun i => (i,u i)) := by rfl
  rw [hd,rawTerms,pairedTerms]
  simp only [List.flatMap_map]
  let f (i : Nat) := [plusExp (variant p D) u i,minusExp (variant p D) u i]
  let g (i : Nat) := pairedPowers p D (i,u i)
  change (List.range 5).flatMap f=(List.range 5).flatMap g
  have hs (xs : List Nat) (hEq : ∀ k∈xs, f k=g k) : xs.flatMap f=xs.flatMap g := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons]
      rw [hEq a List.mem_cons_self,ih (fun j hj => hEq j (List.mem_cons_of_mem _ hj))]
  apply hs
  intro k hk
  have hh := h k (List.mem_range.mp hk)
  unfold f g plusExp minusExp pairedPowers
  rw [fixedOrder_eq,fixedWeight_eq,show weight p D*k+(rootOrder p D-u k)=weight p D*k+rootOrder p D-u k by omega]

end A401089.SelfNegativeScale
