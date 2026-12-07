from fractions import Fraction as F
def main():
    count=0
    left=[]
    for t in range(11,26):
        for s in range(t,51-t):
            v=s+t
            if v<27:continue
            count+=1
            hi=min(188,s*t,6*s+13*(t-6))
            if F(s*t,v)+F(188-hi,24)<=F(324,45):
                left.append((s,t))
    assert left==[(14,14)]
    n=[n for n in range(189) if F(14*14,28)+F(188-n,24)<=F(324,45)]
    assert n==list(range(184,189))
    assert all(27-(196-i)>6 for i in n)
    print(count,'ordered size pairs ; unique pair',left[0])
    print('balanced edge floor',min(n),'; high eigenvalue count at least',27-(196-min(n)))
if __name__=='__main__':
    main()
