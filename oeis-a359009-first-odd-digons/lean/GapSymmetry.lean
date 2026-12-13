import CanonicalRunReplay

namespace A359009.GapSymmetry
open Lean.Grind Std

structure Gaps where
  x : Int
  y : Int
  z : Int
  w : Int

def order (G : Gaps) := G.x+G.y+G.z+G.w
def positive (G : Gaps) := 0<G.x ∧ 0<G.y ∧ 0<G.z ∧ 0<G.w
def ready (G : Gaps) := G.x≤G.z∧G.y≤G.w

abbrev Label := Int×Int
abbrev Pair := Label×Label

def labels (G : Gaps) : Pair := ((0,G.x),(G.x+G.y,G.x+G.y+G.z))
def swapChord (p : Label) : Label := (p.2,p.1)
def mapLabel (n : Int) (f : Int→Int) (p : Label) : Label := (f p.1%n,f p.2%n)
def mapPair (n : Int) (f : Int→Int) (p : Pair) : Pair := (mapLabel n f p.1,mapLabel n f p.2)

def eqChord (p q : Label) : Prop := p=q∨p=swapChord q
def eqPair (p q : Pair) : Prop :=
  (eqChord p.1 q.1 ∧ eqChord p.2 q.2) ∨ (eqChord p.1 q.2 ∧ eqChord p.2 q.1)

theorem simple_mod (i n : Int) (L : 0≤i) (U : i<n) : i%n=i := Int.emod_eq_of_lt L U

theorem negative_mod (i n : Int) (L : 0≤i) (U : i<n) : (i-n)%n=i := by
  rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod,simple_mod i n L U]

theorem rotation (G : Gaps) (H : positive G) :
    eqPair (mapPair (order G) (fun i=>i-(G.x+G.y)) (labels G))
      (labels ⟨G.z,G.w,G.x,G.y⟩) := by
  obtain ⟨X,Y,Z,W⟩ := H
  unfold labels mapPair mapLabel order eqPair eqChord
  dsimp only
  have A : 0-(G.x+G.y)=G.z+G.w-(G.x+G.y+G.z+G.w) := by omega
  have B : G.x-(G.x+G.y)=G.z+G.w+G.x-(G.x+G.y+G.z+G.w) := by omega
  have C : G.x+G.y+G.z-(G.x+G.y)=G.z := by omega
  rw [A,B,negative_mod _ _ (by omega) (by omega),negative_mod _ _ (by omega) (by omega)]
  rw [Int.sub_self,C,Int.zero_emod,simple_mod _ _ (by omega) (by omega)]
  exact Or.inr ⟨Or.inl rfl,Or.inl rfl⟩

theorem reflection (G : Gaps) (H : positive G) :
    eqPair (mapPair (order G) (fun i=>G.x-i) (labels G))
      (labels ⟨G.x,G.w,G.z,G.y⟩) := by
  obtain ⟨X,Y,Z,W⟩ := H
  unfold labels mapPair mapLabel order eqPair eqChord swapChord
  dsimp only
  have A : G.x-(G.x+G.y)=G.x+G.w+G.z-(G.x+G.y+G.z+G.w) := by omega
  have B : G.x-(G.x+G.y+G.z)=G.x+G.w-(G.x+G.y+G.z+G.w) := by omega
  rw [Int.sub_zero,Int.sub_self,Int.zero_emod,simple_mod _ _ (by omega) (by omega),A,B]
  rw [negative_mod _ _ (by omega) (by omega),negative_mod _ _ (by omega) (by omega)]
  exact Or.inl ⟨Or.inr rfl,Or.inr rfl⟩

theorem rotate_reflect (G : Gaps) (H : positive G) :
    eqPair (mapPair (order G) (fun i=>G.x+G.y+G.z-i) (labels G))
      (labels ⟨G.z,G.y,G.x,G.w⟩) := by
  obtain ⟨X,Y,Z,W⟩ := H
  unfold labels mapPair mapLabel order eqPair eqChord swapChord
  dsimp only
  have A : G.x+G.y+G.z-G.x=G.z+G.y := by omega
  have B : G.x+G.y+G.z-(G.x+G.y)=G.z := by omega
  have C : G.x+G.y+G.z=G.z+G.y+G.x := by omega
  rw [Int.sub_zero,Int.sub_self,Int.zero_emod,A,B,C]
  rw [simple_mod _ _ (by omega) (by omega),simple_mod _ _ (by omega) (by omega),
    simple_mod _ _ (by omega) (by omega)]
  exact Or.inr ⟨Or.inr rfl,Or.inr rfl⟩

theorem identity_map (G : Gaps) (H : positive G) :
    eqPair (mapPair (order G) id (labels G)) (labels G) := by
  obtain ⟨X,Y,Z,W⟩ := H
  unfold mapPair mapLabel order labels eqPair eqChord
  simp only [id,Int.zero_emod]
  rw [simple_mod _ _ (by omega) (by omega),simple_mod _ _ (by omega) (by omega),
    simple_mod _ _ (by omega) (by omega)]
  exact Or.inl ⟨Or.inl rfl,Or.inl rfl⟩

theorem normalize (G : Gaps) (H : positive G) :
    ∃ K : Gaps,∃ f : Int→Int, positive K ∧ order K=order G ∧ ready K ∧
      ((∃ t : Int,f=(fun i=>i+t))∨(∃ t : Int,f=(fun i=>t-i))) ∧
      eqPair (mapPair (order G) f (labels G)) (labels K) := by
  have H0 := H
  obtain ⟨X,Y,Z,W⟩ := H
  by_cases A : G.x≤G.z <;> by_cases B : G.y≤G.w
  · exact ⟨G,id,H0,rfl,⟨A,B⟩,Or.inl ⟨0,by funext; simp⟩,identity_map G H0⟩
  · exact ⟨⟨G.x,G.w,G.z,G.y⟩,fun i=>G.x-i,⟨X,W,Z,Y⟩,by unfold order; dsimp; omega,
        ⟨A,show G.w≤G.y by omega⟩,Or.inr ⟨G.x,rfl⟩,reflection G H0⟩
  · exact ⟨⟨G.z,G.y,G.x,G.w⟩,fun i=>G.x+G.y+G.z-i,⟨Z,Y,X,W⟩,by unfold order; dsimp; omega,
        ⟨show G.z≤G.x by omega,B⟩,Or.inr ⟨G.x+G.y+G.z,rfl⟩,rotate_reflect G H0⟩
  · refine ⟨⟨G.z,G.w,G.x,G.y⟩,fun i=>i-(G.x+G.y),⟨Z,W,X,Y⟩,by unfold order; dsimp; omega,
      ⟨show G.z≤G.x by omega,show G.w≤G.y by omega⟩,Or.inl ⟨-(G.x+G.y),by funext; omega⟩,rotation G H0⟩

theorem reduced_window (G : Gaps) (H : positive G) (J : ready G) :
    let a := G.x
    let b := G.x+G.y
    let c := G.x+G.y+G.z
    0<a ∧ a<b ∧ b<c ∧ c<order G ∧ b+a≤c ∧ c<order G-b+a+1 := by
  obtain ⟨X,Y,Z,W⟩ := H
  obtain ⟨A,B⟩ := J
  unfold order
  dsimp only
  omega

end A359009.GapSymmetry
