import Init.Omega

namespace SideSixGroupCertificate

def distanceNumerator (a b x y : Nat) : Int :=
  let overlap : Int := (a+b-6 : Nat)
  let dot := overlap + (if b==6 then (x : Int) else 0) + (if a==6 then (y : Int) else 0)
  6*(((x : Int)+1)^2+a-1+((y : Int)+1)^2+b-1-2*dot) -
    ((a : Int)+x-b-y)^2

def flag (d : Nat) : Nat := if d==6 then 1 else 0

theorem pairThresholdTable :
    [2,4,6].all (fun a =>
      [2,4,6].all (fun b =>
        (List.range (4+flag a+flag b)).all (fun x =>
          (List.range (4+flag a+flag b-x)).all (fun y =>
            distanceNumerator a b x y < 144)))) = true := by decide

theorem normalBranch (N mass cap M S : Int) (hn : N≥130) (hc : cap≥N)
    (hd : cap≤4*S+2*M) (hl : mass≥cap+2*S+M) (hu : mass≤186) : False := by omega

theorem mainGroupLarger (N mass cap M S G z : Int) (hn : N≥130) (hc : cap≥N)
    (hd : cap≤4*S+2*M) (hl : mass≥cap+(4-z)*S-(4-2*z)*G+M)
    (hu : mass≤186) (hz : z = -1 ∨ z = 0 ∨ z = 1) : 2*G>S := by
  rcases hz with h | h | h <;> subst z <;> omega

theorem largeGroupDegree (S G d : Int) (hs : 22≤S)
    (hg : 2*G>S) (hd : d≤15-G) (hd' : d=2 ∨ d=4 ∨ d=6) : d=2 := by omega

theorem largeGroupImpossible (N S G : Int) (hs : S≤31)
    (hn : 130≤N) (hg : 2*G>S) (hl : N≤6*S-4*G) : False := by omega

#print axioms distanceNumerator
#print axioms flag
#print axioms pairThresholdTable
#print axioms normalBranch
#print axioms mainGroupLarger
#print axioms largeGroupDegree
#print axioms largeGroupImpossible
end SideSixGroupCertificate
