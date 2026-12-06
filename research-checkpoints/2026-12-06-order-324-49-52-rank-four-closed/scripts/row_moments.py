# Cube-diagonal bounds on the possible number of high neighbors.
def admissible_high(t,i):
    n,l,h,a,b,c,_,_,_,H=t
    d=(l,h)[i];S=a+b+c;P=a*b+a*c+b*c;Q=a*b*c
    m=S*(d*d+d)-P*d+Q-Q//n
    for j in range(max(0,d-(n-H)+int(i==0)),min(d,H-int(i==1))+1):
        tr=d**3+2*d*d+d*l+(h-l)*j-m
        if 0<=tr<=d*(d-1) and tr%2==0:yield j

