for d in range(37,45):
    assert d*9>d*(45-d)
assert 9*36-152==172
assert 4*36<172
print('Base degree at most 36; equality needs neighbor-degree sum at least 172.')
print('If the site is on a side with at most four sites, maximum degree is 35.')
