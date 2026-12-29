"use strict"; function f() { return this === undefined; } print(f()); try { noexiste = 1; } catch (e) { print(e.name); } try { Object.freeze({ a: 1 }).a = 2; } catch (e) { print(e.name); }
