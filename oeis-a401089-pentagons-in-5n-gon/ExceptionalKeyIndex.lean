import ExceptionalAnchors

namespace A401089.ExceptionalKeyIndex
open EvenPartition ExceptionalAnchors EvenExceptionalGeometry PentagonEvenOrbit OrbitComplement

def extra (a : Nat) : Nat := if a%3=0 then (if (a/3)%2=0 then 45 else 25) else 0

theorem lift_injective (b : Nat) (hb : 0<b) (t u : List Nat) (ht : t∈expected 3)
    (hu : u∈expected 3) (he : liftOffsets b t=liftOffsets b u) : t=u := by
  have htL : t.length=5 := by obtain ⟨a,c,d,e,f,h⟩ := shape_expected t ht; simp [h]
  have huL : u.length=5 := by obtain ⟨a,c,d,e,f,h⟩ := shape_expected u hu; simp [h]
  apply List.ext_getElem (htL.trans huL.symm)
  intro i hi hui
  have hi5 : i<5 := by omega
  have Ei := congrFun he (i:Int)
  unfold liftOffsets at Ei
  rw [show ((i:Int)%5).toNat=i by omega, getElem!_pos t i hi, getElem!_pos u i hui] at Ei
  exact Nat.eq_of_mul_eq_mul_left hb (Int.ofNat.inj Ei)

theorem positive_nodup (P : Int→RationalCauchy.Completion×RationalCauchy.Completion) (b p : Nat) :
    (positiveAt P b p).Nodup := by
  have H := parity_and_uniqueness.2.2.2
  unfold positiveAt
  split
  · split
    · exact H.sublist List.filter_sublist
    · exact List.nodup_nil
  · exact (H.sublist (List.filter_sublist (l:=expected 3))).sublist List.filter_sublist

theorem flatMap_fixed_length {α β : Type} (A : List α) (f : α→List β) (m : Nat)
    (hf : ∀ x, (f x).length=m) : (A.flatMap f).length=A.length*m := by
  induction A with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,hf,ih,Nat.add_mul,Nat.add_comm]

theorem flatMap_nodup {α β : Type} (A : List α) (f : α→List β) (hd : A.Nodup)
    (hr : ∀ x∈A,(f x).Nodup)
    (hc : ∀ x∈A, ∀ y∈A, x≠y → ∀ z∈f x,z∉f y) : (A.flatMap f).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    rw [List.nodup_cons] at hd
    refine ⟨hr x (by simp),ih hd.2 (fun y hy => hr y (by simp [hy]))
      (fun y hy w hw => hc y (by simp [hy]) w (by simp [hw])),?_⟩
    intro z hz w hw E
    obtain ⟨y,hy,hw⟩ := List.mem_flatMap.mp hw
    have hxy : x≠y := fun h => hd.1 (h ▸ hy)
    exact hc x (by simp) y (by simp [hy]) hxy z hz (E ▸ hw)

def anchors (a p : Nat) : List Int := (List.range (2*a)).map fun k => ((2*k+p:Nat):Int)

theorem anchors_mem (a p : Nat) (hp : p<2) (s : Int) :
    s∈anchors a p ↔ 0≤s ∧ s<4*(a:Int) ∧ s%2=p := by
  unfold anchors
  rw [List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨hn,hL,hP⟩
    refine ⟨s.toNat/2,List.mem_range.mpr (by omega),by omega⟩

noncomputable def rows {a : Nat} (S : Setup a) (b p : Nat) : List (Int×(Int→Int)) :=
  (anchors a p).flatMap fun s => (positiveAt S.phase b p).map fun t => (s,liftOffsets b t)

theorem rows_length {a : Nat} (S : Setup a) (b p : Nat) :
    (rows S b p).length=(2*a)*(positiveAt S.phase b p).length := by
  unfold rows
  rw [flatMap_fixed_length _ _ _ (fun _ => List.length_map _)]
  simp [anchors]

theorem rows_member {a : Nat} (S : Setup a) (b p : Nat) (hp : p<2) (s : Int) (e : Int→Int) :
    (s,e)∈rows S b p ↔
      (0≤s ∧ s<4*(a:Int) ∧ s%2=p) ∧ ∃ t∈positiveAt S.phase b p,e=liftOffsets b t := by
  simp only [rows,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨z,hz,t,ht,rfl,he⟩
    exact ⟨(anchors_mem a p hp z).mp hz,t,ht,he.symm⟩
  · rintro ⟨hz,t,ht,rfl⟩
    exact ⟨s,(anchors_mem a p hp s).mpr hz,t,ht,rfl,rfl⟩

theorem rows_nodup {a : Nat} (S : Setup a) (b p : Nat) (hb : 0<b) (hp : p<2) :
    (rows S b p).Nodup := by
  apply flatMap_nodup
  · rw [anchors,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_range : (List.range (2*a)).Nodup).imp (fun h H => h (by omega))
  · intro s hs
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (positive_nodup S.phase b p)
    intro t u ht hu htu he
    have hP := (anchors_mem a p hp s).mp hs
    have hm : (s%2).toNat=p := by omega
    rw [← hm] at ht hu
    exact htu (lift_injective b hb t u
      ((positiveAt_member S.phase b s t).mp ht).1
      ((positiveAt_member S.phase b s u).mp hu).1 (congrArg Prod.snd he))
  · intro x _ y _ hxy z hz hw
    obtain ⟨t,_,he⟩ := List.mem_map.mp hz
    obtain ⟨u,_,hf⟩ := List.mem_map.mp hw
    exact hxy (congrArg Prod.fst (he.trans hf.symm))

theorem exception_index {a : Nat} (S : Setup a) :
    ∃ F : Fin ((2*a)*extra a) → (Int×(Int→Int)), (∀ i j,F i=F j → i=j) ∧
      ∀ s e,exceptionKey S s e ↔ ∃ i,F i=(s,e) := by
  by_cases h3 : a%3=0
  · let b := a/3
    have hA : a=b*3 := by omega
    have hb : 0<b := by have := S.positive; omega
    have hcasts : ((2*a:Nat):Int)=2*(a:Int) := by omega
    have counts := positive_exceptional_counts S.phase (2*a) b hb (by omega) S.h0
      (by rw [hcasts,show 10*(2*(a:Int))=20*(a:Int) by omega]; exact S.hN)
      S.add S.unit (fun j hj hj' => S.upper j hj (by omega))
      (fun j hj hj' => S.exact j hj (by omega))
    let A := rows S b 0 ++ rows S b 1
    have hLen : A.length=(2*a)*extra a := by
      simp only [A,List.length_append,rows_length,← Nat.mul_add,positiveAt_total _ _ counts,extra,h3,ite_true,b]
    have hNodup : A.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨rows_nodup S b 0 hb (by decide),rows_nodup S b 1 hb (by decide),?_⟩
      rintro ⟨s,e⟩ h ⟨s',e'⟩ h' E
      have h0 := (rows_member S b 0 (by decide) s e).mp h
      have h1 := (rows_member S b 1 (by decide) s' e').mp h'
      have he := congrArg Prod.fst E
      omega
    have hMem (s : Int) (e : Int→Int) : (s,e)∈A ↔ exceptionKey S s e := by
      simp only [A,List.mem_append]
      constructor
      · intro h
        have common (p : Nat) (hp : p<2) (h : (s,e)∈rows S b p) : exceptionKey S s e := by
          obtain ⟨⟨hL,hH,hp'⟩,t,ht,he⟩ := (rows_member S b p hp s e).mp h
          have hEq : (s%2).toNat=p := by omega
          rw [← hEq] at ht
          obtain ⟨hT,hM,hP⟩ := (positiveAt_member S.phase b s t).mp ht
          exact ⟨b,hb,hA,t,hT,he,hL,hH,hP,hM⟩
        exact h.elim (common 0 (by decide)) (common 1 (by decide))
      · rintro ⟨b',_,hA',t,hT,he,hL,hH,hP,hM⟩
        have hb' : b'=b := by omega
        subst b'
        have ht := (positiveAt_member S.phase b s t).mpr ⟨hT,hM,hP⟩
        by_cases hp : s%2=0
        · left
          exact (rows_member S b 0 (by decide) s e).mpr ⟨⟨hL,hH,hp⟩,t,by simpa [hp] using ht,he⟩
        · right
          have hp : s%2=1 := by omega
          exact (rows_member S b 1 (by decide) s e).mpr ⟨⟨hL,hH,hp⟩,t,by simpa [hp] using ht,he⟩
    let F (i : Fin ((2*a)*extra a)) : Int×(Int→Int) := A[i.val]'(by rw [hLen]; exact i.isLt)
    refine ⟨F,fun i j h => Fin.ext (hNodup.getElem_inj.mp h),?_⟩
    intro s e
    rw [← hMem]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i,hLen ▸ hi⟩,he⟩
    · rintro ⟨i,hi⟩
      exact List.mem_iff_getElem.mpr ⟨i.val,by rw [hLen]; exact i.isLt,hi⟩
  · have h : (2*a)*extra a=0 := by simp [extra,h3]
    refine ⟨fun _ => (0,fun _ => 0),fun i _ _ => False.elim (by have := i.isLt; omega),?_⟩
    intro s e
    constructor
    · rintro ⟨b,_,hA,_⟩
      exact False.elim (h3 (by omega))
    · rintro ⟨i,_⟩
      have := i.isLt
      omega

end A401089.ExceptionalKeyIndex
