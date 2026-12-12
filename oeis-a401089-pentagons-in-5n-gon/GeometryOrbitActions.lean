import OddCount

namespace A401089.GeometryOrbitActions
open Lean.Grind Std RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords GeometryResidueBridge
attribute [local instance] Ring.intCast Semiring.natCast

theorem reduce_periodic {B : Type} (f : Int→B) (hp : ∀ j,f (j+5)=f j)
    (j : Int) : f j=f (j%5) := by
  have h (a : Int) (k : Nat) : f (a+5*(k:Int))=f a := by
    induction k with
    | zero => rw [show a+5*(0:Nat)=a by omega]
    | succ k ih => rw [show a+5*((k+1:Nat):Int)=a+5*(k:Int)+5 by omega,hp,ih]
  have hI (a k : Int) : f (a+5*k)=f a := by
    by_cases hb : 0≤k
    · have hh : (k.toNat:Int)=k := by omega
      simpa only [hh] using h a k.toNat
    · have hh : ((-k).toNat:Int)= -k := by omega
      have H := h (a+5*k) (-k).toNat
      rw [hh,show a+5*k+5*(-k)=a by omega] at H
      exact H.symm
  calc
    f j=f (j%5+5*(j/5)) := congrArg f (Int.emod_add_mul_ediv _ _).symm
    _=f (j%5) := hI _ _

theorem sum5_shift {B : Type} [CommRing B] (f : Int→B) (hp : ∀ j,f (j+5)=f j) (i : Int) :
    sum5 (fun j => f (j+i))=sum5 f := by
  let T (i : Int) := sum5 (fun j => f (j+i))
  have H (i : Int) : T (i+1)=T i := by
    unfold T sum5
    dsimp only
    have hh (j : Int) : f (j+(i+1))=f ((j+1)+i) := by congr 1; omega
    rw [hh 0,hh 1,hh 2,hh 3,hh 4]
    have q : (4:Int)+1+i=i+5 := by omega
    rw [q,hp]
    grind
  have hEq := int_step_const T H i
  simpa only [T,Int.add_zero] using hEq

theorem sum5_reverse {B : Type} [CommRing B] (f : Int→B) (hp : ∀ j,f (j+5)=f j) :
    sum5 (fun j => f (-j))=sum5 f := by
  unfold sum5
  dsimp only
  rw [show -(0:Int)=0 by decide,reduce_periodic f hp (-1),reduce_periodic f hp (-2),
    reduce_periodic f hp (-3),reduce_periodic f hp (-4)]
  change f 0+f 4+f 3+f 2+f 1=f 0+f 1+f 2+f 3+f 4
  grind

theorem mode_shift (w : Phase5 Completion) (h : Int→Completion) (hp : ∀ j,h (j+5)=h j) (i : Int) :
    mode w (fun j => h (j+i)) 2=w.atIndex (-2*i)*mode w h 2 := by
  let f (j : Int) := real (h j)*w.atIndex (j*2)
  have hF (j : Int) : f (j+5)=f j := by
    unfold f; rw [hp]
    congr 1
    apply phase5_eq_of_mod
    omega
  have he (j : Int) : real (h (j+i))*w.atIndex (j*2)=w.atIndex (-2*i)*f (j+i) := by
    unfold f
    have hIdx : w.atIndex (j*2)=w.atIndex (-2*i)*w.atIndex ((j+i)*2) := by
      rw [← w.add]
      congr 1; omega
    rw [hIdx]; grind
  unfold mode
  rw [sum5_congr (fun j _ _ => he j),← sum5_mul_left,sum5_shift f hF i]

theorem mode_reverse (w : Phase5 Completion) (h : Int→Completion) (hp : ∀ j,h (j+5)=h j) :
    mode w (fun j => h (-j)) 2=conj (mode w h 2) := by
  let f (j : Int) := real (h j)*w.atIndex (j*2)
  have hF (j : Int) : f (j+5)=f j := by
    unfold f; rw [hp]
    congr 1
    apply phase5_eq_of_mod
    omega
  have hh (j : Int) : real (h (-j))*w.atIndex (j*2)=conj (f (-j)) := by
    unfold f
    rw [conj_mul,w.conjugate,show -(-j*2)=j*2 by omega]
    rfl
  unfold mode
  rw [sum5_congr (fun j _ _ => hh j),← sum5_conj,sum5_reverse f hF]

theorem data_shift (P : Int→Completion×Completion) (n : Int) (w : Phase5 Completion)
    (s i : Int) (e : Int→Int) (h : OffsetData P n w s e) :
    OffsetData P n w s (fun j => e (j+i)) := by
  obtain ⟨hS,hSN,hB,hP,hM,hMode,hFit⟩ := h
  let f (j : Int) := (circleZ P (e j)).re
  have hF (j : Int) : f (j+5)=f j := by unfold f; rw [hP]
  refine ⟨hS,hSN,fun j => hB (j+i),?_,?_,?_,?_⟩
  · intro j
    dsimp only
    rw [show j+5+i=j+i+5 by omega,hP]
  · change 0<sum5 (fun j => f (j+i))
    rwa [sum5_shift f hF i]
  · change mode w (fun j => f (j+i)) 2=0
    rw [mode_shift w f hF i]
    change _*mode w (fun j => (circleZ P (e j)).re) 2=0
    rw [hMode,Semiring.mul_zero]
  · intro j
    have H := hFit (j+i)
    dsimp only
    rw [show j+1+i=j+i+1 by omega]
    exact H

theorem data_reverse (P : Int→Completion×Completion) (n : Int) (w : Phase5 Completion)
    (s : Int) (e : Int→Int) (h : OffsetData P n w s e) :
    OffsetData P n w s (fun j => e (-j)) := by
  obtain ⟨hS,hSN,hB,hP,hM,hMode,hFit⟩ := h
  let f (j : Int) := (circleZ P (e j)).re
  have hF (j : Int) : f (j+5)=f j := by unfold f; rw [hP]
  refine ⟨hS,hSN,fun j => hB (-j),?_,?_,?_,?_⟩
  · intro j
    have h := hP (-(j+5))
    rw [show -(j+5)+5= -j by omega] at h
    exact h.symm
  · change 0<sum5 (fun j => f (-j))
    rwa [sum5_reverse f hF]
  · change mode w (fun j => f (-j)) 2=0
    rw [mode_reverse w f hF]
    change conj (mode w (fun j => (circleZ P (e j)).re) 2)=0
    rw [hMode]; rfl
  · intro j
    have H := hFit (-(j+1))
    rw [show -(j+1)+1= -j by omega] at H
    dsimp only
    omega

end A401089.GeometryOrbitActions
