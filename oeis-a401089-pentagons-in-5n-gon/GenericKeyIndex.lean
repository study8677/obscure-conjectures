import EvenPartition

namespace A401089.GenericKeyIndex
open EvenGenericBridge EvenScaledGeneric GenericOrbitCount GenericTemplateGeometry EvenPartition

theorem integer_shape (a u p : Nat) (r : Bool) (ha : 0<a) (hL : a≤u) (hU : u≤2*a) (hp : p<5)
    (j : Int) :
    template a u (if r then (p:Int)-j else j-p)=
      (base a u (index p r (j%5).toNat):Int) := by
  let k := (j%5).toNat
  have hK : (k:Int)=j%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hk : k<5 := by have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5); omega
  have hArg : (if r then (p:Int)-j else j-p)%5=
      (if r then (p:Int)-k else (k:Int)-p)%5 := by rw [hK]; cases r <;> simp <;> omega
  have he : template a u (if r then (p:Int)-j else j-p)=
      template a u (if r then (p:Int)-k else (k:Int)-p) := by unfold template; rw [hArg]
  rw [he]
  have h := template_scaled_base 1 a u p k (by decide) ha hL hU hp hk r
  simpa only [Nat.one_mul] using h

def extendShape (f : Fin 5→Nat) (j : Int) : Int :=
  f ⟨(j%5).toNat,by have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5); omega⟩

theorem extendShape_witness (a : Nat) (ha : 0<a) (f : Fin 5→Nat) :
    geometricGeneric a (extendShape f) ↔
      ∃ g : Nat→Nat, family a g ∧ ∀ k : Fin 5, f k=g k.val := by
  constructor
  · rintro ⟨u,p,r,hL,hU,hPar,hp,hF⟩
    let v := u.toNat
    have pV : (v:Int)=u := Int.toNat_of_nonneg (by omega)
    have hL' : a≤v := by omega
    have hU' : v≤2*a := by omega
    have hvp : v%2=a%2 := by omega
    refine ⟨fun k => base a v (index p r k),⟨v,p,r,hL',hU',hvp,hp,fun _ _ => rfl⟩,?_⟩
    intro k
    have H := hF (k.val:Int)
    rw [← pV,integer_shape a v p r ha hL' hU' hp] at H
    have h1 : ((k.val:Int)%5).toNat=k.val := by have := k.isLt; omega
    have h2 : extendShape f (k.val:Int)=(f k:Int) := by
      unfold extendShape
      congr 1
      apply congrArg f
      apply Fin.ext
      exact h1
    rw [h2,h1] at H
    exact Int.ofNat.inj H
  · rintro ⟨g,⟨u,p,r,hL,hU,hPar,hp,he⟩,hF⟩
    refine ⟨(u:Int),p,r,by omega,by omega,by omega,hp,?_⟩
    intro j
    rw [integer_shape a u p r ha hL hU hp]
    unfold extendShape
    rw [hF]
    simp only
    rw [he]
    · have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5)
      omega

theorem geometric_generic_index (a : Nat) (ha : 0<a) :
    ∃ F : Fin (5*a) → (Int→Int), (∀ i j,F i=F j → i=j) ∧
      ∀ e,geometricGeneric a e ↔ ∃ i,F i=e := by
  obtain ⟨R,hInj,hEx⟩ := generic_orbit_cardinality a ha
  let F := fun i => extendShape (R i)
  have restrict (f : Fin 5→Nat) (k : Fin 5) : extendShape f (k.val:Int)=(f k:Int) := by
    unfold extendShape
    congr 1
    apply congrArg f
    apply Fin.ext
    change ((k.val:Int)%5).toNat=k.val
    have H := k.isLt
    omega
  refine ⟨F,?_,?_⟩
  · intro i j eq
    apply hInj
    funext k
    have E := congrFun eq (k.val:Int)
    change extendShape (R i) (k.val:Int)=extendShape (R j) (k.val:Int) at E
    rw [restrict,restrict] at E
    omega
  · intro e
    constructor
    · intro h
      let f (k : Fin 5) := (e (k.val:Int)).toNat
      have E : extendShape f=e := by
        funext j
        obtain ⟨u,p,r,hL,hU,hP,hp,he⟩ := h
        have pp (a' : Int) : e a'=e (a'%5) := by
          rw [he,he]
          unfold template
          cases r <;> simp <;>
            first | rw [show ((p:Int)-a')%5=((p:Int)-(a'%5))%5 by omega] |
              rw [show (a'-(p:Int))%5=(a'%5-(p:Int))%5 by omega]
        let t := (j%5).toNat
        have tEq : (t:Int)=j%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
        have hB : 0≤e (t:Int) := by
          let u' := u.toNat
          have hU' : (u':Int)=u := Int.toNat_of_nonneg (by omega)
          have h := he (t:Int)
          rw [← hU',integer_shape a u' p r ha (by omega) (by omega) hp] at h
          omega
        change (((e (t:Int)).toNat:Nat):Int)=e j
        rw [Int.toNat_of_nonneg hB,tEq,← pp]
      have hF := (extendShape_witness a ha f).mp (E.symm ▸ h)
      obtain ⟨i,hi⟩ := (hEx f).mp hF
      exact ⟨i,by change extendShape (R i)=e; rw [hi,E]⟩
    · rintro ⟨i,rfl⟩
      exact (extendShape_witness a ha _).mpr ((hEx _).mpr ⟨i,rfl⟩)


theorem generic_key_index (a : Nat) (ha : 0<a) :
    ∃ F : Fin ((2*a)*(5*a)) → (Int×(Int→Int)), (∀ i j,F i=F j → i=j) ∧
      ∀ s e,genericKey a s e ↔ ∃ i,F i=(s,e) := by
  obtain ⟨G,hInj,hEx⟩ := geometric_generic_index a ha
  let n := 2*a
  let n' := 5*a
  have hn : 0<n := by unfold n; omega
  let j (i : Fin (n*n')) : Fin n' := ⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr
    (Nat.mul_comm n n' ▸ i.isLt)⟩
  let F (i : Fin (n*n')) : Int×(Int→Int) :=
    (((2*(i.val%n)+a%2:Nat):Int),G (j i))
  refine ⟨F,?_,?_⟩
  · intro i l eq
    have hA := congrArg Prod.fst eq
    change ((2*(i.val%n)+a%2:Nat):Int)=((2*(l.val%n)+a%2:Nat):Int) at hA
    have hM : i.val%n=l.val%n := by omega
    have hI := hInj (j i) (j l) (congrArg Prod.snd eq)
    have hD : i.val/n=l.val/n := congrArg Fin.val hI
    apply Fin.ext
    have e1 := Nat.mod_add_div i.val n
    have e2 := Nat.mod_add_div l.val n
    rw [hM,hD,e2] at e1
    exact e1.symm
  · intro s e
    constructor
    · rintro ⟨h0,hS,hP,hG⟩
      obtain ⟨k,hk⟩ := (hEx e).mp hG
      let r := s.toNat/2
      have hr : r<n := by unfold r n; omega
      have hA : ((2*r+a%2:Nat):Int)=s := by unfold r; omega
      have H : r+n*k.val<n*n' := by
        have ho := Nat.mul_le_mul_left n (show k.val+1≤n' by exact Nat.succ_le_of_lt k.isLt)
        rw [Nat.mul_add,Nat.mul_one] at ho
        omega
      let i : Fin (n*n') := ⟨r+n*k.val,H⟩
      have hM : i.val%n=r := by unfold i; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
      have hD : i.val/n=k.val := by
        unfold i; rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hr,Nat.zero_add]
      have heq : j i=k := Fin.ext hD
      refine ⟨i,?_⟩
      change (((2*(i.val%n)+a%2:Nat):Int),G (j i))=(s,e)
      rw [hM,hA,heq,hk]
    · rintro ⟨i,eq⟩
      have hs : ((2*(i.val%n)+a%2:Nat):Int)=s := congrArg Prod.fst eq
      have he : G (j i)=e := congrArg Prod.snd eq
      have hm := Nat.mod_lt i.val hn
      refine ⟨by omega,by have hm' : i.val%n<2*a := hm; omega,by omega,(hEx e).mpr ⟨j i,he⟩⟩

end A401089.GenericKeyIndex
