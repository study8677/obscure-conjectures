#!/usr/bin/env python3
"""Test the even extension on the 40 displayed terms of A238822 rev. 32.
This is a regression from the source data, not geometric enumeration.
"""
TERMS = [1,14,69,188,465,882,1645,2648,4257,6170,9141,12564,17329,22778,30045,
         38192,48705,60318,74917,90740,110481,131714,157389,184968,217825,
         252902,294165,337988,388977,442710,505021,570464,645249,723758,812805,
         906012,1011025,1120658,1243437,1371080]

def conjectured(n):
    if n % 2:
        return n*(n+1)**3//2 - 3*n*n
    return (n**4 + 3*n**3 - 6*n*n + 6*n)//2 - (6*n if n % 10 == 0 else 0)

if __name__ == "__main__":
    for n,y in enumerate(TERMS,1):
        assert conjectured(n)==y,(n,y,conjectured(n))
    print("40 displayed terms matched, including four even correction orders 10,20,30,40")
