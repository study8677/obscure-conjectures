assert 10-1<10
assert max(b for b in range(1,10,2))*2==18
assert (697+3*25)//2==386
assert 25*24//2+9*5+9*8//2==381
assert 19*6>7*16
assert 22*8>172
for a in range(1,10):
    private=lambda d:d-(a-1)//2
    assert private(24)>0 and private(26)>=22
    if a<=7:
        assert private(22)>=19
print("size-two maximum 18; private limits at 22,24,26: 18,0,21")
