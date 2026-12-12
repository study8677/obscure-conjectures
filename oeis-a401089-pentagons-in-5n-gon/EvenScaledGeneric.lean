import EvenGenericBridge
import EvenExceptionalCompleteness

namespace A401089.EvenScaledGeneric
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge GenericTemplateGeometry GeometryOrbitActions EvenGenericBridge OrbitComplement
open GenericOrbitCount
open PentagonEvenOrbit

def values (g : Nat→Nat) : List Nat := [g 0,g 1,g 2,g 3,g 4]
def vertexShape (D u p : Nat) (r c : Bool) (j : Nat) : Nat :=
  let b := base D u (index p r j)
  if c then 10*D-b else b

theorem generic_list_iff (D : Nat) (t : List Nat) :
    t∈generic D ↔ ∃ u p : Nat, ∃ r c : Bool, D≤u ∧ u≤2*D ∧ p<5 ∧
      t=values (vertexShape D u p r c) := by
  have simple (u : Nat) (r c : Bool) :
      let t := [u,4*D-u,6*D-u,5*D,2*D+u]
      let t' := if r then t.reverse else t
      let t'' := if c then complement D t' else t'
      ∀ v, v∈rotations t'' ↔ ∃ p,p<5 ∧ v=values (vertexShape D u p r c) := by
    dsimp only
    intro v
    unfold rotations
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have h := List.mem_range.mp hi
      cases r <;> cases c
      all_goals
        have A : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
        rcases A with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact ⟨0,by decide,rfl⟩ | exact ⟨1,by decide,rfl⟩ |
        exact ⟨2,by decide,rfl⟩ | exact ⟨3,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      cases r <;> cases c
      all_goals
        have A : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
        rcases A with rfl|rfl|rfl|rfl|rfl
      all_goals apply List.mem_map.mpr
      all_goals first | exact ⟨0,by decide,rfl⟩ | exact ⟨1,by decide,rfl⟩ |
        exact ⟨2,by decide,rfl⟩ | exact ⟨3,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩
  constructor
  · intro h
    obtain ⟨u,hu,H⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have hb := List.mem_range.mp hj
    let u := j+D
    have hL : D≤u := by unfold u; omega
    have hU : u≤2*D := by unfold u; omega
    rcases List.mem_append.mp H with H | H
    · rcases List.mem_append.mp H with H | H
      · obtain ⟨p,hp,he⟩ := (simple u false false t).mp H
        exact ⟨u,p,false,false,hL,hU,hp,he⟩
      · obtain ⟨p,hp,he⟩ := (simple u false true t).mp H
        exact ⟨u,p,false,true,hL,hU,hp,he⟩
    · rcases List.mem_append.mp H with H | H
      · obtain ⟨p,hp,he⟩ := (simple u true false t).mp H
        exact ⟨u,p,true,false,hL,hU,hp,he⟩
      · obtain ⟨p,hp,he⟩ := (simple u true true t).mp H
        exact ⟨u,p,true,true,hL,hU,hp,he⟩
  · rintro ⟨u,p,r,c,hL,hU,hp,he⟩
    have hu : u∈(List.range (D+1)).map (·+D) :=
      List.mem_map.mpr ⟨u-D,List.mem_range.mpr (by omega),by omega⟩
    apply List.mem_flatMap.mpr
    refine ⟨u,hu,?_⟩
    have h := (simple u r c t).mpr ⟨p,hp,he⟩
    cases r <;> cases c
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr h)))

theorem values_eq {f g : Nat→Nat} (h : values f=values g) :
    ∀ k,k<5 → f k=g k := by
  intro k hk
  have H := congrArg (fun t : List Nat => t[k]!) h
  have e : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> exact H

theorem template_scaled_base (b D u p j : Nat) (hb : 0<b) (hD : 0<D)
    (hL : D≤u) (hU : u≤2*D) (hp : p<5) (hj : j<5) (r : Bool) :
    template ((b*D:Nat):Int) (b*u:Nat) (if r then (p:Int)-j else (j:Int)-p)=
      ((b*base D u (index p r j):Nat):Int) := by
  let A : Int := (b*D:Nat)
  let U : Int := (b*u:Nat)
  have hA : 0<A := by
    have k := Nat.mul_pos hb hD
    unfold A; omega
  have hAL : A≤U := by
    have k := Nat.mul_le_mul_left b hL
    unfold A U; omega
  have hAU : U≤3*A := by
    have H := Nat.mul_le_mul_left b (show u≤3*D by omega)
    have hh : b*(3*D)=3*(b*D) := by grind
    rw [hh] at H
    unfold A U
    omega
  have PM : (if r then (p:Int)-j else (j:Int)-p)%5=(index p r j:Int) := by
    cases r <;> unfold index <;> simp <;> omega
  rw [template_positive_coords _ _ _ hA hAL hAU,PM]
  have hK := index_lt p r j
  generalize _he : index p r j=k at hK ⊢
  have h : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
  rcases h with h|h|h|h|h <;> rw [h] <;> simp [base,A,U]
  all_goals
    first | (rw [Int.ofNat_sub (by omega : u≤4*D)]; simp only [Int.natCast_mul]; grind) |
      (rw [Int.ofNat_sub (by omega : u≤6*D)]; simp only [Int.natCast_mul]; grind) | grind


theorem scaled_coords_all (b D u p : Nat) (r : Bool) (e : Int→Int) (v : Nat→Nat)
    (hb : 0<b) (hD : 0<D) (hL : D≤u) (hU : u≤2*D) (hp : p<5)
    (hE : ∀ j,e (j+5)=e j)
    (hScale : ∀ k : Nat,k<5 → e k=((b*v k:Nat):Int))
    (c : Bool) (hV : values v=values (vertexShape D u p r c)) :
    let a : Int := (b*D:Nat)
    let t : Int := (b*u:Nat)
    ∀ j:Int, e j=if c then 10*a-template a t (if r then (p:Int)-j else j-p)
      else template a t (if r then (p:Int)-j else j-p) := by
  dsimp only
  intro j
  let a : Int := (b*D:Nat)
  let t : Int := (b*u:Nat)
  let k := (j%5).toNat
  have K : (k:Int)=j%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hk : k<5 := by have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5); omega
  have harg : (if r then (p:Int)-j else j-p)%5=
        (if r then (p:Int)-(k:Int) else (k:Int)-p)%5 := by
    rw [K]
    cases r <;> simp <;> omega
  have hT : template a t (if r then (p:Int)-j else j-p)=
      template a t (if r then (p:Int)-(k:Int) else (k:Int)-p) := by unfold template; rw [harg]
  have hEJ : e j=e (k:Int) := by rw [K]; exact reduce_periodic e hE j
  rw [hEJ,hScale k hk,hT,template_scaled_base b D u p k hb hD hL hU hp hk r,values_eq hV k hk]
  unfold vertexShape
  cases c
  · rfl
  · dsimp only
    have hM : base D u (index p r k)≤10*D := by
      have hh := index_lt p r k
      generalize eq : index p r k=j' at hh ⊢
      have G : j'=0∨j'=1∨j'=2∨j'=3∨j'=4 := by omega
      rcases G with rfl|rfl|rfl|rfl|rfl <;> simp [base] <;> omega
    simp only [ite_true]
    rw [Nat.mul_sub_left_distrib,Int.ofNat_sub (Nat.mul_le_mul_left b hM)]
    simp [Int.natCast_mul]
    grind

theorem template_transform_mean (P : Int→Completion×Completion) (a u : Int) (p : Nat) (r : Bool) :
    sum5 (fun j => (circleZ P (template a u (if r then (p:Int)-j else j-p))).re)=
      sum5 (fun j => (circleZ P (template a u j)).re) := by
  let f (j : Int) := (circleZ P (template a u j)).re
  have hp (j : Int) : f (j+5)=f j := by unfold f; rw [template_period]
  cases r
  · exact sum5_shift f hp (-(p:Int))
  · let g (j : Int) := f (j+p)
    have hG (j : Int) : g (j+5)=g j := by unfold g; rw [show j+5+(p:Int)=j+(p:Int)+5 by omega,hp]
    have hh (j : Int) : (p:Int)-j= -j+p := by omega
    change sum5 (fun j => f ((p:Int)-j))=sum5 f
    rw [sum5_congr (fun j _ _ => congrArg f (hh j))]
    change sum5 (fun j => g (-j))=sum5 f
    rw [sum5_reverse g hG,sum5_shift f hp p]

theorem positive_scaled_generic (P : Int→Completion×Completion) (a b D : Nat)
    (ha0 : 0<a) (hb : 0<b) (haB : a=b*D) (hD : 0<D)
    (h0 : P 0=(1,0)) (hN : P (20*(a:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*(a:Int) → 0<(P j).2)
    (s : Int) (e : Int→Int) (v : Nat→Nat)
    (hd : OffsetData P (2*(a:Int))
      (unitPhase5 P (2*(a:Int)) (by omega) h0 (by rwa [show 10*(2*(a:Int))=20*(a:Int) by omega]) ha hu
        (by intro j hj h; exact hs j hj (by omega))) s e)
    (hScale : ∀ k : Nat,k<5 → e k=((b*v k:Nat):Int))
    (hV : values v∈generic D) :
    geometricGeneric a e ∧ s%2=(a:Int)%2 := by
  obtain ⟨u,p,r,c,hl,hh,hp,hv⟩ := (generic_list_iff D _).mp hV
  have hEq := scaled_coords_all b D u p r e v hb hD hl hh hp hd.2.2.2.1 hScale c hv
  let U : Int := (b*u:Nat)
  have hL : (a:Int)≤U := by have k := Nat.mul_le_mul_left b hl; unfold U; omega
  have hH : U≤2*(a:Int) := by
    have h := Nat.mul_le_mul_left b hh
    rw [show b*(2*D)=2*a by rw [haB]; grind] at h
    unfold U; omega
  change ∀ j, e j=(if c then 10*((b*D:Nat):Int)-template (b*D:Nat) U
    (if r then (p:Int)-j else j-p) else template (b*D:Nat) U (if r then (p:Int)-j else j-p)) at hEq
  rw [← haB] at hEq
  cases c
  · have eEq : ∀ j, e j=template a U (if r then (p:Int)-j else j-p) := hEq
    let k : Int := if r then (p:Int)-3 else (p:Int)+3
    have hK : e k=5*(a:Int) := by
      rw [eEq]
      have H : (if r then (p:Int)-k else k-p)=3 := by cases r <;> simp [k] <;> omega
      rw [H]
      simp [template]
    have hU0 : e p=U := by
      rw [eEq,show (if r then (p:Int)-(p:Int) else (p:Int)-(p:Int))=0 by simp]
      simp [template]
    have p1 := (hd.2.2.1 k).2.2
    have p2 := (hd.2.2.1 p).2.2
    rw [hK] at p1
    rw [hU0] at p2
    exact ⟨⟨U,p,r,hL,hH,by omega,hp,eEq⟩,by omega⟩
  · exfalso
    let g (j : Int) := template a U (if r then (p:Int)-j else j-p)
    have ee : e=fun j=>10*(a:Int)-g j := funext hEq
    have m := hd.2.2.2.2.1
    rw [ee] at m
    have flip := complement_geom_mean P (2*(a:Int)) h0 (by rwa [show 10*(2*(a:Int))=20*(a:Int) by omega]) ha hu g
    rw [show 5*(2*(a:Int))=10*(a:Int) by omega] at flip
    rw [flip,show sum5 (fun j => (circleZ P (g j)).re)=_ from template_transform_mean P a U p r] at m
    have hP := ((generic_mean_positive_range P a U (by omega) h0 hN ha hu hs
      (by omega) (by omega)).mpr ⟨hL,by omega⟩).2
    grind


theorem scaled_generic_if_geometric (a b D : Nat) (hb : 0<b) (hD : 0<D)
    (hA : a=b*D) (e : Int→Int) (v : Nat→Nat)
    (hScale : ∀ k : Nat,k<5 → e k=((b*v k:Nat):Int))
    (hG : geometricGeneric a e) :
    values v∈generic D := by
  obtain ⟨u,p,r,hL,hU,hP,hp,he⟩ := hG
  have eq : u=((b*v p:Nat):Int) := by
    have h := he (p:Int)
    rw [show (if r then (p:Int)-(p:Int) else (p:Int)-(p:Int))=0 by simp] at h
    have hT : template a u 0=u := by simp [template]
    rw [hT,hScale p hp] at h
    exact h.symm
  let t := v p
  have hL' : D≤t := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← hA]
    rw [eq] at hL
    unfold t
    omega
  have hU' : t≤2*D := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [show b*(2*D)=2*a by rw [hA]; grind]
    rw [eq] at hU
    unfold t
    omega
  apply (generic_list_iff D _).mpr
  refine ⟨t,p,r,false,hL',hU',hp,?_⟩
  have hv (k : Nat) (hk : k<5) : v k=vertexShape D t p r false k := by
    have H := he (k:Int)
    rw [hScale k hk,eq,hA,template_scaled_base b D t p k hb hD hL' hU' hp hk r] at H
    have hh : b*v k=b*base D t (index p r k) := by omega
    exact Nat.eq_of_mul_eq_mul_left hb hh
  unfold values
  rw [hv 0 (by decide),hv 1 (by decide),hv 2 (by decide),hv 3 (by decide),hv 4 (by decide)]

end A401089.EvenScaledGeneric
