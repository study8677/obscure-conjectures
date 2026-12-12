import BlockDecomposition

namespace EquilateralChord.ScaleResidue
open Lean.Grind

def other (q d x : Int) : Int := q*(d/2)-x

theorem ediv_mod_product (x q d : Int) (hq : 0<q) (hd : 0<d) :
    (x%(q*d))/q=(x/q)%d := by
  let a := x/q
  let b := a/d
  let s := a%d
  let r := x%q
  have r0 : 0≤r := Int.emod_nonneg x (by omega)
  have rq : r<q := Int.emod_lt_of_pos x hq
  have s0 : 0≤s := Int.emod_nonneg a (by omega)
  have sd : s<d := Int.emod_lt_of_pos a hd
  have e1 : r+q*a=x := by dsimp [r,a]; rw [Int.emod_def]; omega
  have e2 : s+d*b=a := by dsimp [s,b]; rw [Int.emod_def]; omega
  have s1 : q*(s+1)≤q*d := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add,Int.mul_one] at s1
  have pos : 0<q*d := Int.mul_pos hq hd
  have rr : x%(q*d)=r+q*s := by
    apply ((Int.ediv_emod_unique (a:=x) (b:=q*d) (q:=b) (r:=r+q*s) pos).mpr ?_).2
    refine ⟨?_,by have z:=Int.mul_nonneg (by omega : 0≤q) s0; omega,by omega⟩
    calc
      r+q*s+q*d*b = r+q*(s+d*b) := by grind
      _ = x := by rw [e2,e1]
  rw [rr,Int.add_mul_ediv_left _ _ (by omega : q≠0),Int.ediv_eq_zero_of_lt r0 rq,Int.zero_add]

theorem common_reflection_residue (q d a : Int) (hq : 0<q)
    (e : a%q=(other q d a)%q) :
    a%q=0 ∨ 2*(a%q)=q := by
  let r := a%q
  have a0 : 0≤r := Int.emod_nonneg a (by omega)
  have rq : r<q := Int.emod_lt_of_pos a hq
  have e' : r=(-r)%q := by
    have z : (q*(d/2))%q=0 := by simp
    unfold other at e
    rw [Int.sub_emod,z,Int.zero_sub] at e
    exact e
  by_cases he : r=0
  · exact Or.inl he
  · have em : (-r)%q=q-r := by
      have h := (Int.ediv_emod_unique (a:= -r) (b:=q) (q:= -1) (r:=q-r) hq).mpr
        ⟨by omega,by omega,by omega⟩
      exact h.2
    exact Or.inr (by omega)

theorem residue_scaling (q a r p : Int) (_hq : 0<q) (rp : 2*r=q*p) (ar : a%q=r) :
    q*(2*(a/q)+p)=2*a := by
  have h : a%q=a-q*(a/q) := Int.emod_def a q
  rw [ar] at h
  calc
    q*(2*(a/q)+p)=2*(q*(a/q))+q*p := by grind
    _ = 2*a := by omega

theorem scaled_quotients (q d a r p : Int) (hq : 0<q) (hd : 0<d)
    (rp : 2*r=q*p) (ar : a%q=r) (pt : p=0 ∨ p=1) :
    let t := 2*(a/q)+p
    (a%(q*d))/q=(t/2)%d ∧
      ((other q d a)%(q*d))/q=(d/2-(t+1)/2)%d := by
  dsimp only
  have rr0 : 0≤r := ar ▸ Int.emod_nonneg a (by omega)
  have rrq : r<q := ar ▸ Int.emod_lt_of_pos a hq
  have expand_a : r+q*(a/q)=a := by rw [←ar,Int.emod_def]; omega
  have ex : (other q d a)/q = d/2-(a/q)-p := by
    have K := (Int.ediv_emod_unique (a:=other q d a) (b:=q) (q:=d/2-a/q-p) (r:=r) hq).mpr
    apply And.left
    apply K
    refine ⟨?_,rr0,rrq⟩
    unfold other
    calc
      r+q*(d/2-a/q-p)=q*(d/2)-q*(a/q)+r-q*p := by grind
      _=q*(d/2)-a := by omega
  rw [ediv_mod_product _ _ _ hq hd,ediv_mod_product _ _ _ hq hd,ex]
  rcases pt with hp|hp <;> rw [hp] <;> constructor <;> congr 1 <;> omega

end EquilateralChord.ScaleResidue
