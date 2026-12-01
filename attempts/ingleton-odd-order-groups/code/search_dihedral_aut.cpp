#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <string>
#include <iomanip>

using namespace std;

struct Group {
    int n;
    vector<int> mul; // n*n
    vector<int> inv;
    vector<int> gens;

    inline int op(int a, int b) const { return mul[a * n + b]; }

    void init(function<int(int, int)> fn) {
        mul.resize(n * n);
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                mul[a * n + b] = fn(a, b);
        inv.resize(n);
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                if (op(a, b) == 0) { inv[a] = b; break; }
        // Find minimal-ish generating set
        vector<bool> vis(n, false);
        vis[0] = true;
        vector<int> el = {0};
        gens.clear();
        for (int x = 1; x < n; ++x) {
            if (!vis[x]) {
                gens.push_back(x);
                vis[x] = true;
                el.push_back(x);
                for (size_t i = 0; i < el.size(); ++i)
                    for (int g : gens) {
                        int v = op(el[i], g);
                        if (!vis[v]) { vis[v] = true; el.push_back(v); }
                    }
            }
        }
    }

    int elem_order(int x) const {
        int c = 1, cur = x;
        while (cur != 0) { cur = op(cur, x); c++; }
        return c;
    }

    // Enumerate ALL involutory automorphisms of G (for small G with 2 or 3 generators!)
    vector<vector<int>> find_involutory_auts(int max_auts = 20000) const {
        int d = gens.size();
        // Precompute elements by order
        vector<int> g_ord(d);
        vector<vector<int>> cands(d);
        for (int i = 0; i < d; ++i) {
            g_ord[i] = elem_order(gens[i]);
            for (int x = 1; x < n; ++x)
                if (elem_order(x) == g_ord[i]) cands[i].push_back(x);
        }

        // Express every element as a word in gens via BFS
        vector<int> parent(n, -1), pgen(n, -1);
        vector<int> bfs = {0};
        parent[0] = 0;
        for (size_t i = 0; i < bfs.size(); ++i) {
            int u = bfs[i];
            for (int j = 0; j < d; ++j) {
                int v = op(u, gens[j]);
                if (parent[v] == -1) {
                    parent[v] = u;
                    pgen[v] = j;
                    bfs.push_back(v);
                }
            }
        }

        vector<vector<int>> invols;
        vector<int> img(d);
        vector<int> phi(n);

        function<void(int)> dfs = [&](int idx) {
            if ((int)invols.size() >= max_auts) return;
            if (idx == d) {
                // Build phi via BFS order
                phi[0] = 0;
                for (size_t i = 1; i < bfs.size(); ++i) {
                    int v = bfs[i];
                    phi[v] = op(phi[parent[v]], img[pgen[v]]);
                }
                // Check involution FIRST (fast filter!)
                for (int i = 0; i < d; ++i) {
                    if (phi[img[i]] != gens[i]) return;
                }
                // Check homomorphism on all (x, gen)
                for (int x = 1; x < n; ++x) {
                    for (int j = 0; j < d; ++j) {
                        if (phi[op(x, gens[j])] != op(phi[x], img[j])) return;
                    }
                }
                // Check bijection (already automatic if phi^2 = id on all x!)
                for (int x = 1; x < n; ++x) {
                    if (phi[phi[x]] != x) return;
                }
                invols.push_back(phi);
                return;
            }
            for (int c : cands[idx]) {
                img[idx] = c;
                dfs(idx + 1);
            }
        };
        dfs(0);
        return invols;
    }

    void check_dihedral_violation(const string& name) const {
        auto invols = find_involutory_auts(10000);
        int M = invols.size();
        vector<int> fix_sz(M);
        for (int i = 0; i < M; ++i) {
            int c = 0;
            for (int x = 0; x < n; ++x) if (invols[i][x] == x) c++;
            fix_sz[i] = c;
        }
        double best = 0.0;
        int bi = -1, bj = -1, bfab = 0, b_ord = 0;
        for (int i = 0; i < M; ++i) {
            for (int j = i + 1; j < M; ++j) {
                int fab = 0;
                for (int x = 0; x < n; ++x)
                    if (invols[i][invols[j][x]] == x) fab++;
                double r = (double)n / ((double)fix_sz[i] * fix_sz[j] * fab * fab);
                if (r > best) {
                    best = r; bi = i; bj = j; bfab = fab;
                    // compute order of alpha*beta
                    int ord = 1;
                    vector<int> cur(n);
                    for (int x = 0; x < n; ++x) cur[x] = invols[i][invols[j][x]];
                    while (true) {
                        bool is_id = true;
                        for (int x = 0; x < n; ++x) if (cur[x] != x) { is_id = false; break; }
                        if (is_id) break;
                        vector<int> nxt(n);
                        for (int x = 0; x < n; ++x) nxt[x] = invols[i][invols[j][cur[x]]];
                        cur.swap(nxt); ord++;
                        if (ord > 200) break;
                    }
                    b_ord = ord;
                }
            }
        }
        cout << "[" << name << "] |H|=" << n << " gens=" << gens.size()
             << " #invol_auts=" << M << " max_ratio=" << fixed << setprecision(5) << best;
        if (bi != -1) {
            cout << " (|Fix(a)|=" << fix_sz[bi] << ", |Fix(b)|=" << fix_sz[bj]
                 << ", |Fix(ab)|=" << bfab << ", ord(ab)=" << b_ord << ")";
        }
        cout << (best > 1.0 + 1e-12 ? " !!! ODD VIOLATOR IN H^4 !!!" : "") << endl;
    }
};

Group make_C3wrC3() {
    Group G; G.n = 81;
    G.init([](int a, int b) {
        int t1=a%3, u1=a/3, t2=b%3, u2=b/3;
        int v1[3]={u1%3,(u1/3)%3,u1/9}, v2[3]={u2%3,(u2/3)%3,u2/9}, v[3];
        for (int i=0;i<3;++i) v[i]=(v1[i]+v2[(i+3-t1)%3])%3;
        return ((v[2]*3+v[1])*3+v[0])*3 + (t1+t2)%3;
    });
    return G;
}

Group make_maxclass_3(int r) {
    int mod = 1; for (int i=0;i<r;++i) mod*=3;
    Group G; G.n = mod*mod*3;
    G.init([mod](int u, int v) {
        int t1=u%3, b1=(u/3)%mod, a1=u/(3*mod);
        int t2=v%3, b2=(v/3)%mod, a2=v/(3*mod);
        int na2=a2, nb2=b2;
        if (t1==1) { na2=(mod-b2)%mod; nb2=(a2-b2+mod)%mod; }
        else if (t1==2) { na2=(b2-a2+mod)%mod; nb2=(mod-a2)%mod; }
        return (((a1+na2)%mod)*mod + ((b1+nb2)%mod))*3 + (t1+t2)%3;
    });
    return G;
}

// 3^{1+2}_+ (27) and 5^{1+2}_+ (125)
Group make_heis(int p) {
    Group G; G.n = p*p*p;
    G.init([p](int a, int b) {
        int z1=a%p, y1=(a/p)%p, x1=a/(p*p);
        int z2=b%p, y2=(b/p)%p, x2=b/(p*p);
        return (((x1+x2)%p)*p + ((y1+y2)%p))*p + ((z1+z2+x1*y2)%p);
    });
    return G;
}

// C_p \rtimes C_q
Group make_Fpq(int p, int q, int lam) {
    Group G; G.n = p*q;
    vector<int> pw(q, 1); for (int i=1;i<q;++i) pw[i]=(pw[i-1]*lam)%p;
    G.init([p,q,pw](int a, int b) {
        return ((a/q + pw[a%q]*(b/q))%p)*q + ((a%q + b%q)%q);
    });
    return G;
}

// F_5^2 \rtimes C_3 (75)
Group make_F75() {
    Group G; G.n = 75;
    int mp[3][4] = {{1,0,0,1},{0,4,1,4},{4,1,4,0}};
    G.init([mp](int a, int b) {
        int t1=a%3, y1=(a/3)%5, x1=a/15;
        int t2=b%3, y2=(b/3)%5, x2=b/15;
        int x=(x1+mp[t1][0]*x2+mp[t1][1]*y2)%5;
        int y=(y1+mp[t1][2]*x2+mp[t1][3]*y2)%5;
        return (x*5+y)*3 + (t1+t2)%3;
    });
    return G;
}

// Free 2-gen Burnside B(2, 3) of order 27? That's 3^{1+2}_+!
// Free 2-gen class-3 3-group of exponent 9 (or quotient of order 81, 243):
// Let's also build (C_3 x C_9) \rtimes C_3 (maximal class 81, 243) and 3-groups of order 81!
// Let's build ALL 2-gen semidirect products (C_9 x C_3) \rtimes C_3!
Group make_27x3_semidirect(int a00, int a01, int a10, int a11) {
    // on Z/9 x Z/3: (x, y) -> (a00*x + 3*a01*y mod 9, a10*x + a11*y mod 3)
    Group G; G.n = 81;
    int m[3][4];
    m[0][0]=1; m[0][1]=0; m[0][2]=0; m[0][3]=1;
    m[1][0]=a00; m[1][1]=a01; m[1][2]=a10; m[1][3]=a11;
    // m[2] = m[1]^2
    auto apply = [&](int t, int x, int y) -> pair<int,int> {
        for (int i=0;i<t;++i) {
            int nx = (a00*x + 3*a01*y) % 9;
            int ny = (a10*x + a11*y) % 3;
            x = nx; y = ny;
        }
        return {x, y};
    };
    G.init([apply](int u, int v) {
        int t1=u%3, y1=(u/3)%3, x1=u/9;
        int t2=v%3, y2=(v/3)%3, x2=v/9;
        auto p = apply(t1, x2, y2);
        return (((x1+p.first)%9)*3 + ((y1+p.second)%3))*3 + (t1+t2)%3;
    });
    return G;
}

int main() {
    make_heis(3).check_dihedral_violation("3^{1+2}_+ (27)");
    make_heis(5).check_dihedral_violation("5^{1+2}_+ (125)");
    make_C3wrC3().check_dihedral_violation("C3 wr C3 (81)");
    make_maxclass_3(1).check_dihedral_violation("MaxClass 3^3 (27)");
    make_maxclass_3(2).check_dihedral_violation("MaxClass 3^5 (243)");
    make_Fpq(7, 3, 2).check_dihedral_violation("C7 rtimes C3 (21)");
    make_Fpq(13, 3, 3).check_dihedral_violation("C13 rtimes C3 (39)");
    make_Fpq(11, 5, 3).check_dihedral_violation("C11 rtimes C5 (55)");
    make_F75().check_dihedral_violation("F5^2 rtimes C3 (75)");
    // (C9 x C3) rtimes C3 with [1, 1; 1, 1]: check cube:
    // (x,y)->(x+3y, x+y)->(4x+6y, 2x+2y)->(x, 0)? Let's check [1, 1; 1, 1]^3 on (1,0):
    // (1,0)->(1,1)->(4,2)->(10=1, 6=0)! On (0,1): (0,1)->(3,1)->(6,1)->(9=0, 1)! YES, order 3!
    make_27x3_semidirect(1, 1, 1, 1).check_dihedral_violation("(C9xC3) rtimes C3 (81)");
    make_27x3_semidirect(4, 1, 1, 1).check_dihedral_violation("(C9xC3) rtimes C3 v2 (81)");
    return 0;
}
